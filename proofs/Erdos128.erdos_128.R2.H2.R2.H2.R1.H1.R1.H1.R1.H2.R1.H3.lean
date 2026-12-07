import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

/-! An exact certificate for the Vega13 mass stratum. The proof checks every selector row, half-mass identity and graph-energy inequality. -/

namespace W113Vega13.AffineSelectors
open scoped BigOperators
variable {V : Type*} [Fintype V]
noncomputable def line (A : V → V → ℤ) (w : V → ℝ) (i : V) : ℝ :=
  ∑ j, (A i j : ℝ) * w j
noncomputable def energy (R : V → V → Prop) [DecidableRel R] (s : V → ℝ) : ℝ :=
  ∑ i, ∑ j, if R i j then s i * s j else 0
theorem doubled_mass (A : V → V → ℤ) (D : ℤ) (w : V → ℝ)
    (hcol : ∀ j, 2 * (∑ i, A i j) = D) :
    2 * (∑ i, line A w i) = (D : ℝ) * ∑ j, w j := by
  unfold line
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, ← mul_assoc]
  have hc : (2 : ℝ) * (∑ i, (A i j : ℝ)) = (D : ℝ) := by exact_mod_cast hcol j
  rw [hc]
theorem energy_div (R : V → V → Prop) [DecidableRel R] (L : V → ℝ) (D : ℝ) :
    energy R (fun i => L i / D) = energy R L / D ^ 2 := by
  unfold energy
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · simp only [if_pos h, div_mul_div_comm, pow_two]
  · simp only [if_neg h, zero_div]
theorem half_of_margin
    (R : V → V → Prop) [DecidableRel R] (w : V → ℝ) (hw : (∑ j, w j) = 1)
    (A : V → V → ℤ) (D : ℤ) (hD : 0 < D)
    (hcol : ∀ j, 2 * (∑ i, A i j) = D)
    (hrow : ∀ i, 0 ≤ line A w i ∧ line A w i ≤ (D : ℝ) * w i)
    (hm : 0 ≤ (∑ j, w j)^2 - 25 * energy R (line A w) / (D : ℝ)^2) :
    ∃ s : V → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧ (∑ i, s i) = 1/2 ∧
      25 * energy R s ≤ 1 := by
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  refine ⟨fun i => line A w i / (D : ℝ), ?_, ?_, ?_⟩
  · intro i
    exact ⟨div_nonneg (hrow i).1 hd.le, (div_le_iff₀ hd).2 (by
      simpa only [mul_comm (D : ℝ)] using (hrow i).2)⟩
  · rw [← Finset.sum_div]
    apply (div_eq_iff (ne_of_gt hd)).2
    have h := doubled_mass A D w hcol
    rw [hw, mul_one] at h
    linarith
  · rw [energy_div, ← mul_div_assoc]
    rw [hw, one_pow] at hm
    linarith
theorem half_of_mixture {K : Type*} [Fintype K] [Nonempty K]
    (R : V → V → Prop) [DecidableRel R] (w : V → ℝ) (hw : (∑ j, w j) = 1)
    (A : K → V → V → ℤ) (D : K → ℤ) (a : K → ℝ)
    (hD : ∀ k, 0 < D k) (ha : ∀ k, 0 < a k)
    (hcol : ∀ k j, 2 * (∑ i, A k i j) = D k)
    (hrow : ∀ k i, 0 ≤ line (A k) w i ∧ line (A k) w i ≤ (D k : ℝ) * w i)
    (hm : 0 ≤ ∑ k, a k * ((∑ j, w j)^2 - 25 * energy R (line (A k) w) / (D k : ℝ)^2)) :
    ∃ s : V → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧ (∑ i, s i) = 1/2 ∧
      25 * energy R s ≤ 1 := by
  classical
  let m (k : K) := (∑ j, w j)^2 - 25 * energy R (line (A k) w) / (D k : ℝ)^2
  have hx : ∃ k, 0 ≤ m k := by
    by_contra h
    have hneg (k : K) : a k * m k < 0 :=
      mul_neg_of_pos_of_neg (ha k) (lt_of_not_ge (fun hk => h ⟨k, hk⟩))
    have hn : (∑ k, a k * m k) < ∑ _k : K, (0 : ℝ) := by
      apply Finset.sum_lt_sum
      · exact fun k _ => (hneg k).le
      · obtain ⟨k⟩ := ‹Nonempty K›
        exact ⟨k, Finset.mem_univ k, hneg k⟩
    rw [Finset.sum_const_zero] at hn
    exact (not_lt_of_ge hm) hn
  obtain ⟨k, hk⟩ := hx
  exact half_of_margin R w hw (A k) (D k) (hD k) (hcol k) (hrow k) hk
end W113Vega13.AffineSelectors

namespace W113Vega13.PackedRadix
abbrev Coeff (n : ℕ) := Fin n → ℤ
def pack (base : ℤ) : {n : ℕ} → Coeff n → ℤ
  | 0, _ => 0
  | _ + 1, f => f 0 + base * pack base (fun i => f i.succ)
theorem pack_add (base : ℤ) {n : ℕ} (f g : Coeff n) :
    pack base (fun i => f i + g i) = pack base f + pack base g := by
  induction n with
  | zero => simp only [pack, add_zero]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    ring
theorem pack_sub (base : ℤ) {n : ℕ} (f g : Coeff n) :
    pack base (fun i => f i - g i) = pack base f - pack base g := by
  induction n with
  | zero => simp only [pack, sub_zero]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    ring
theorem pack_scale (base k : ℤ) {n : ℕ} (f : Coeff n) :
    pack base (fun i => k * f i) = k * pack base f := by
  induction n with
  | zero => simp only [pack, mul_zero]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f i.succ)]
    ring
theorem pack_zero (base : ℤ) (n : ℕ) : pack base (fun _ : Fin n => (0 : ℤ)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pack, ih, mul_zero, add_zero]
def linearCombination {n : ℕ} (terms : List (ℕ × Coeff n)) : Coeff n :=
  fun i => (terms.map fun t => (t.1 : ℤ) * t.2 i).sum
theorem pack_combination (base : ℤ) {n : ℕ} (terms : List (ℕ × Coeff n)) :
    pack base (linearCombination terms) =
      (terms.map fun t => (t.1 : ℤ) * pack base t.2).sum := by
  induction terms with
  | nil =>
    exact pack_zero base n
  | cons a t ih =>
    have heq : linearCombination (a :: t) =
        fun i => (a.1 : ℤ) * a.2 i + linearCombination t i := by
      funext i
      simp only [linearCombination, List.map_cons, List.sum_cons]
    rw [heq, pack_add, pack_scale, ih]
    simp only [List.map_cons, List.sum_cons]
def checkGuards (base guard : ℤ) : ℕ → ℤ → Bool
  | 0, _ => true
  | n + 1, value => decide (guard ≤ value % base) && checkGuards base guard n (value / base)
theorem checkGuards_sound (base guard : ℤ) {n : ℕ} (f : Coeff n)
    (hb : 0 < base) (hbound : ∀ i, 0 ≤ guard + f i ∧ guard + f i < base)
    (hc : checkGuards base guard n (pack base (fun i => guard + f i)) = true) :
    ∀ i, 0 ≤ f i := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    let tail : Coeff n := fun i => f i.succ
    let tv : ℤ := pack base (fun i => guard + tail i)
    change (decide (guard ≤ (guard + f 0 + base * tv) % base) &&
      checkGuards base guard n ((guard + f 0 + base * tv) / base)) = true at hc
    obtain ⟨hhead, htail⟩ := Bool.and_eq_true_iff.mp hc
    have hh : 0 ≤ f 0 := by
      have hh' := of_decide_eq_true hhead
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (hbound 0).1 (hbound 0).2] at hh'
      linarith
    have hq : (guard + f 0 + base * tv) / base = tv := by
      rw [Int.add_mul_ediv_left _ _ (ne_of_gt hb),
        Int.ediv_eq_zero_of_lt (hbound 0).1 (hbound 0).2, zero_add]
    rw [hq] at htail
    have htail' : ∀ i, 0 ≤ tail i := ih tail (fun i => hbound i.succ) htail
    exact Fin.cases hh (fun i => htail' i)
def sumPacked (terms : List (ℕ × ℤ)) : ℤ :=
  (terms.map fun t => (t.1 : ℤ) * t.2).sum
def totalWeight {α : Type*} (terms : List (ℕ × α)) : ℕ := (terms.map Prod.fst).sum
theorem combination_abs_bound {n : ℕ} (terms : List (ℕ × Coeff n)) (bound : ℤ)
    (_hb : 0 ≤ bound) (ht : ∀ t ∈ terms, ∀ i, -bound ≤ t.2 i ∧ t.2 i ≤ bound) :
    ∀ i, -(totalWeight terms : ℤ) * bound ≤ linearCombination terms i ∧
       linearCombination terms i ≤ (totalWeight terms : ℤ) * bound := by
  induction terms with
  | nil =>
    intro i
    simp only [totalWeight, linearCombination, List.map_nil, List.sum_nil, Int.natCast_zero,
      neg_zero, zero_mul, le_refl, and_self]
  | cons a t ih =>
    intro i
    have ha := ht a (List.mem_cons_self) i
    have hrest := ih (fun u hu => ht u (List.mem_cons_of_mem a hu)) i
    have hw : (0 : ℤ) ≤ a.1 := Int.natCast_nonneg _
    have hlo := mul_le_mul_of_nonneg_left ha.1 hw
    have hhi := mul_le_mul_of_nonneg_left ha.2 hw
    simp only [totalWeight, linearCombination, List.map_cons, List.sum_cons, Int.natCast_add]
    dsimp only [totalWeight, linearCombination] at hrest
    constructor <;> nlinarith only [hrest.1, hrest.2, hlo, hhi]
structure Entry (n : ℕ) where
  coeff : Coeff n
  value : ℤ
def entriesCoeff {n : ℕ} (ts : List (ℕ × Entry n)) : List (ℕ × Coeff n) :=
  ts.map fun t => (t.1, t.2.coeff)
def entriesValue {n : ℕ} (ts : List (ℕ × Entry n)) : List (ℕ × ℤ) :=
  ts.map fun t => (t.1, t.2.value)
def Correct {n : ℕ} (base bound : ℤ) (e : Entry n) : Prop :=
  e.value = pack base e.coeff ∧ ∀ i, -bound ≤ e.coeff i ∧ e.coeff i ≤ bound
theorem entries_pack {n : ℕ} (base bound : ℤ) (ts : List (ℕ × Entry n))
    (ht : ∀ t ∈ ts, Correct base bound t.2) :
    pack base (linearCombination (entriesCoeff ts)) = sumPacked (entriesValue ts) := by
  rw [pack_combination]
  unfold sumPacked entriesValue entriesCoeff
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro t hmem
  dsimp only [Function.comp_apply]
  rw [(ht t hmem).1]
theorem entries_bound {n : ℕ} (base bound : ℤ) (ts : List (ℕ × Entry n))
    (hb : 0 ≤ bound) (ht : ∀ t ∈ ts, Correct base bound t.2) (i : Fin n) :
    -(totalWeight ts : ℤ) * bound ≤ linearCombination (entriesCoeff ts) i ∧
      linearCombination (entriesCoeff ts) i ≤ (totalWeight ts : ℤ) * bound := by
  have h := combination_abs_bound (entriesCoeff ts) bound hb
    (by
      intro t hmem j
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hmem
      exact (ht u hu).2 j) i
  have hweight : totalWeight (entriesCoeff ts) = totalWeight ts := by
    clear h ht
    induction ts with
    | nil => rfl
    | cons u us ih =>
      change u.1 + totalWeight (entriesCoeff us) = u.1 + totalWeight us
      rw [ih]
  rw [hweight] at h
  exact h
def checkPacked {n : ℕ} (base guard bound : ℤ) (lhs rhs : List (ℕ × Entry n)) : Bool :=
  decide (0 ≤ bound ∧ bound * ((totalWeight lhs : ℤ) + (totalWeight rhs : ℤ)) < guard ∧
    2 * guard ≤ base) &&
    checkGuards base guard n (pack base (fun _ : Fin n => guard) +
      sumPacked (entriesValue lhs) - sumPacked (entriesValue rhs))
theorem checkPacked_sound {n : ℕ} (base guard bound : ℤ) (lhs rhs : List (ℕ × Entry n))
    (hl : ∀ t ∈ lhs, Correct base bound t.2) (hr : ∀ t ∈ rhs, Correct base bound t.2)
    (hc : checkPacked base guard bound lhs rhs = true) :
    ∀ i, 0 ≤ linearCombination (entriesCoeff lhs) i - linearCombination (entriesCoeff rhs) i := by
  obtain ⟨hbound', hcheck⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hb, hsize, hbase⟩ := of_decide_eq_true hbound'
  let l := linearCombination (entriesCoeff lhs)
  let r := linearCombination (entriesCoeff rhs)
  have hmass : 0 ≤ (totalWeight lhs : ℤ) + (totalWeight rhs : ℤ) :=
    add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hg : 0 < guard := lt_of_le_of_lt (mul_nonneg hb hmass) hsize
  have hpos : 0 < base := by linarith
  have hlim (i : Fin n) : 0 ≤ guard + (l i - r i) ∧ guard + (l i - r i) < base := by
    have hli := entries_bound base bound lhs hb hl i
    have hri := entries_bound base bound rhs hb hr i
    change -(totalWeight lhs : ℤ) * bound ≤ l i ∧ l i ≤ (totalWeight lhs : ℤ) * bound at hli
    change -(totalWeight rhs : ℤ) * bound ≤ r i ∧ r i ≤ (totalWeight rhs : ℤ) * bound at hri
    constructor <;> nlinarith only [hsize, hbase, hli.1, hli.2, hri.1, hri.2]
  have heq : pack base (fun i => guard + (l i - r i)) =
      pack base (fun _ : Fin n => guard) + sumPacked (entriesValue lhs) -
        sumPacked (entriesValue rhs) := by
    rw [pack_add, pack_sub, entries_pack base bound lhs hl, entries_pack base bound rhs hr]
    ring
  apply checkGuards_sound base guard (fun i => l i - r i) hpos hlim
  rw [heq]
  exact hcheck
end W113Vega13.PackedRadix

namespace W113Vega13.QuadraticCertificate
open scoped BigOperators
abbrev Linear (n : ℕ) := Fin n → ℤ
abbrev Quadratic (n : ℕ) := Fin n → Fin n → ℤ
noncomputable def evalLinear {n : ℕ} (l : Linear n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (l i : ℝ) * x i
noncomputable def eval {n : ℕ} (q : Quadratic n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, (q i j : ℝ) * x i * x j
def add {n : ℕ} (q r : Quadratic n) : Quadratic n := fun i j => q i j + r i j
def sub {n : ℕ} (q r : Quadratic n) : Quadratic n := fun i j => q i j - r i j
def scale {n : ℕ} (a : ℕ) (q : Quadratic n) : Quadratic n := fun i j => (a : ℤ) * q i j
def transpose {n : ℕ} (q : Quadratic n) : Quadratic n := fun i j => q j i
def outer {n : ℕ} (l m : Linear n) : Quadratic n := fun i j => l i * m j
theorem eval_add {n : ℕ} (q r : Quadratic n) (x : Fin n → ℝ) :
    eval (add q r) x = eval q x + eval r x := by
  simp only [eval, add, Int.cast_add, add_mul, Finset.sum_add_distrib]
theorem eval_sub {n : ℕ} (q r : Quadratic n) (x : Fin n → ℝ) :
    eval (sub q r) x = eval q x - eval r x := by
  simp only [eval, sub, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
theorem eval_scale {n : ℕ} (a : ℕ) (q : Quadratic n) (x : Fin n → ℝ) :
    eval (scale a q) x = (a : ℝ) * eval q x := by
  simp only [eval, scale, Int.cast_mul, Int.cast_natCast, mul_assoc, Finset.mul_sum]
theorem eval_transpose {n : ℕ} (q : Quadratic n) (x : Fin n → ℝ) :
    eval (transpose q) x = eval q x := by
  unfold eval transpose
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
theorem eval_outer {n : ℕ} (l m : Linear n) (x : Fin n → ℝ) :
    eval (outer l m) x = evalLinear l x * evalLinear m x := by
  calc
    _ = ∑ i, ∑ j, ((l i : ℝ) * x i) * ((m j : ℝ) * x j) := by
      unfold eval outer
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Int.cast_mul]
      ring
    _ = _ := by
      unfold evalLinear
      symm
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
theorem eval_nonneg_of_coefficients {n : ℕ} (q : Quadratic n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hq : ∀ i j, 0 ≤ q i j) : 0 ≤ eval q x := by
  unfold eval
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (mul_nonneg (Int.cast_nonneg (hq i j)) (hx i)) (hx j)
theorem eval_nonneg_of_symmetric_coefficients {n : ℕ}
    (q : Quadratic n) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hq : ∀ i j, i ≤ j → 0 ≤ q i j + q j i) : 0 ≤ eval q x := by
  have hall (i j : Fin n) : 0 ≤ q i j + q j i := by
    by_cases hij : i ≤ j
    · exact hq i j hij
    · simpa only [add_comm] using hq j i (le_of_not_ge hij)
  have hs := eval_nonneg_of_coefficients (add q (transpose q)) x hx hall
  rw [eval_add, eval_transpose] at hs
  linarith
def combination {n : ℕ} (terms : List (ℕ × Quadratic n)) : Quadratic n :=
  fun i j => (terms.map fun t => (t.1 : ℤ) * t.2 i j).sum
theorem combination_cons {n : ℕ} (t : ℕ × Quadratic n)
    (terms : List (ℕ × Quadratic n)) :
    combination (t :: terms) = add (scale t.1 t.2) (combination terms) := by
  funext i j
  simp only [combination, List.map_cons, List.sum_cons, add, scale]
theorem eval_combination {n : ℕ} (terms : List (ℕ × Quadratic n)) (x : Fin n → ℝ) :
    eval (combination terms) x = (terms.map fun t => (t.1 : ℝ) * eval t.2 x).sum := by
  induction terms with
  | nil =>
    simp only [combination, List.map_nil, List.sum_nil, eval, Int.cast_zero,
      zero_mul, Finset.sum_const_zero]
  | cons t terms ih =>
    rw [combination_cons, eval_add, eval_scale, ih]
    simp only [List.map_cons, List.sum_cons]
theorem eval_combination_nonneg {n : ℕ} (terms : List (ℕ × Quadratic n))
    (x : Fin n → ℝ) (ht : ∀ t ∈ terms, 0 ≤ eval t.2 x) :
    0 ≤ eval (combination terms) x := by
  rw [eval_combination]
  apply List.sum_nonneg
  intro a ha
  obtain ⟨t, ht', rfl⟩ := List.mem_map.mp ha
  exact mul_nonneg (Nat.cast_nonneg t.1) (ht t ht')
abbrev ProductTerm (m : ℕ) := ℕ × Fin m × Fin m
abbrev SquareTerm (n : ℕ) := ℕ × Linear n
def products {n m : ℕ} (forms : Fin m → Linear n)
    (terms : List (ProductTerm m)) : Quadratic n :=
  combination (terms.map fun t => (t.1, outer (forms t.2.1) (forms t.2.2)))
def squares {n : ℕ} (terms : List (SquareTerm n)) : Quadratic n :=
  combination (terms.map fun t => (t.1, outer t.2 t.2))
def generators {n m : ℕ} (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) : Quadratic n :=
  add (add (products forms pt) (squares st)) (scale d density)
theorem eval_products_nonneg {n m : ℕ} (forms : Fin m → Linear n)
    (terms : List (ProductTerm m)) (x : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ evalLinear (forms i) x) : 0 ≤ eval (products forms terms) x := by
  apply eval_combination_nonneg
  intro t ht
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
  rw [eval_outer]
  exact mul_nonneg (hf u.2.1) (hf u.2.2)
theorem eval_squares_nonneg {n : ℕ} (terms : List (SquareTerm n))
    (x : Fin n → ℝ) : 0 ≤ eval (squares terms) x := by
  apply eval_combination_nonneg
  intro t ht
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
  rw [eval_outer]
  exact mul_self_nonneg _
theorem eval_generators_nonneg {n m : ℕ} (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) (x : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ evalLinear (forms i) x) (hd : 0 ≤ eval density x) :
    0 ≤ eval (generators forms pt st d density) x := by
  rw [generators, eval_add, eval_add, eval_scale]
  exact add_nonneg (add_nonneg (eval_products_nonneg forms pt x hf)
    (eval_squares_nonneg st x)) (mul_nonneg (Nat.cast_nonneg d) hd)
def check {n m : ℕ} (lhs : Quadratic n) (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) : Bool :=
  decide (∀ i j : Fin n, i ≤ j →
    0 ≤ sub lhs (generators forms pt st d density) i j +
      sub lhs (generators forms pt st d density) j i)
theorem check_sound {n m : ℕ} (lhs : Quadratic n) (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ i, 0 ≤ evalLinear (forms i) x)
    (hd : 0 ≤ eval density x) (hc : check lhs forms pt st d density = true) :
    0 ≤ eval lhs x := by
  have hr : ∀ i j : Fin n, i ≤ j →
      0 ≤ sub lhs (generators forms pt st d density) i j +
        sub lhs (generators forms pt st d density) j i := of_decide_eq_true hc
  have hs := eval_nonneg_of_symmetric_coefficients
    (sub lhs (generators forms pt st d density)) x hx hr
  rw [eval_sub] at hs
  have hg := eval_generators_nonneg forms pt st d density x hf hd
  linarith
end W113Vega13.QuadraticCertificate

namespace W113Vega13.PackedMatrix
open scoped BigOperators
def pairs : List (Fin 13 × Fin 13) :=
  ((List.finRange 13).flatMap fun i => (List.finRange 13).map fun j => (i, j)).filter
    fun u => decide (u.1 ≤ u.2)
theorem pairs_length : pairs.length = 91 := by decide
def position (k : Fin 91) : Fin 13 × Fin 13 := pairs.get (k.cast pairs_length.symm)
theorem position_complete : ∀ i j : Fin 13, i ≤ j → ∃ k : Fin 91, position k = (i, j) := by
  intro i j hij
  have hmem : (i, j) ∈ pairs := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩, decide_eq_true hij⟩
    exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  obtain ⟨k, hk⟩ := List.get_of_mem hmem
  exact ⟨k.cast pairs_length, hk⟩
def coeffAt (q : (W113Vega13.QuadraticCertificate.Quadratic 13)) (i j : Fin 13) : ℤ :=
  if i = j then q i i else q i j + q j i
def coeff (q : (W113Vega13.QuadraticCertificate.Quadratic 13)) (k : Fin 91) : ℤ := coeffAt q (position k).1 (position k).2
theorem coeffAt_add (q r : (W113Vega13.QuadraticCertificate.Quadratic 13)) (i j : Fin 13) :
    coeffAt (QuadraticCertificate.add q r) i j = coeffAt q i j + coeffAt r i j := by
  by_cases hij : i = j
  · simp only [coeffAt, if_pos hij, QuadraticCertificate.add]
  · simp only [coeffAt, if_neg hij, QuadraticCertificate.add]
    ring
theorem coeffAt_scale (a : ℕ) (q : (W113Vega13.QuadraticCertificate.Quadratic 13)) (i j : Fin 13) :
    coeffAt (QuadraticCertificate.scale a q) i j = (a : ℤ) * coeffAt q i j := by
  by_cases hij : i = j
  · simp only [coeffAt, if_pos hij, QuadraticCertificate.scale]
  · simp only [coeffAt, if_neg hij, QuadraticCertificate.scale, mul_add]
theorem coeffAt_combination (terms : List (ℕ × (W113Vega13.QuadraticCertificate.Quadratic 13))) (i j : Fin 13) :
    coeffAt (QuadraticCertificate.combination terms) i j =
      (terms.map fun t => (t.1 : ℤ) * coeffAt t.2 i j).sum := by
  induction terms with
  | nil =>
    by_cases hij : i = j <;>
      simp only [coeffAt, QuadraticCertificate.combination, List.map_nil, List.sum_nil,
        add_zero, ite_self]
  | cons t ts ih =>
    rw [QuadraticCertificate.combination_cons, coeffAt_add, coeffAt_scale, ih]
    simp only [List.map_cons, List.sum_cons]
structure MatrixEntry where
  matrix : (W113Vega13.QuadraticCertificate.Quadratic 13)
  value : ℤ
def entry (e : MatrixEntry) : PackedRadix.Entry 91 := ⟨coeff e.matrix, e.value⟩
def asEntries (ts : List (ℕ × MatrixEntry)) : List (ℕ × PackedRadix.Entry 91) :=
  ts.map fun t => (t.1, entry t.2)
def asMatrices (ts : List (ℕ × MatrixEntry)) : List (ℕ × (W113Vega13.QuadraticCertificate.Quadratic 13)) :=
  ts.map fun t => (t.1, t.2.matrix)
theorem entry_coefficients (ts : List (ℕ × MatrixEntry)) (k : Fin 91) :
    PackedRadix.linearCombination (PackedRadix.entriesCoeff (asEntries ts)) k =
      coeff (QuadraticCertificate.combination (asMatrices ts)) k := by
  induction ts with
  | nil =>
    change 0 = coeffAt (QuadraticCertificate.combination []) (position k).1 (position k).2
    rw [coeffAt_combination]
    rfl
  | cons t ts ih =>
    change (t.1 : ℤ) * coeff t.2.matrix k +
        PackedRadix.linearCombination (PackedRadix.entriesCoeff (asEntries ts)) k =
      coeff (QuadraticCertificate.combination ((t.1, t.2.matrix) :: asMatrices ts)) k
    unfold coeff
    rw [QuadraticCertificate.combination_cons, coeffAt_add, coeffAt_scale, ih]
    rfl
def check (base guard bound : ℤ) (lhs rhs : List (ℕ × MatrixEntry)) : Bool :=
  PackedRadix.checkPacked base guard bound (asEntries lhs) (asEntries rhs)
theorem check_sound (base guard bound : ℤ) (lhs rhs : List (ℕ × MatrixEntry))
    (hl : ∀ t ∈ lhs, PackedRadix.Correct base bound (entry t.2))
    (hr : ∀ t ∈ rhs, PackedRadix.Correct base bound (entry t.2))
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : check base guard bound lhs rhs = true) :
    QuadraticCertificate.eval (QuadraticCertificate.combination (asMatrices rhs)) x ≤
      QuadraticCertificate.eval (QuadraticCertificate.combination (asMatrices lhs)) x := by
  have hl' (t) (ht : t ∈ asEntries lhs) : PackedRadix.Correct base bound t.2 := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact hl u hu
  have hr' (t) (ht : t ∈ asEntries rhs) : PackedRadix.Correct base bound t.2 := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact hr u hu
  have hp := PackedRadix.checkPacked_sound base guard bound (asEntries lhs) (asEntries rhs)
    hl' hr' hc
  let a := QuadraticCertificate.combination (asMatrices lhs)
  let b := QuadraticCertificate.combination (asMatrices rhs)
  have hcoeff (i j : Fin 13) (hij : i ≤ j) : 0 ≤
      QuadraticCertificate.sub a b i j + QuadraticCertificate.sub a b j i := by
    obtain ⟨k, hk⟩ := position_complete i j hij
    have h := hp k
    rw [entry_coefficients lhs k, entry_coefficients rhs k] at h
    change 0 ≤ coeffAt a (position k).1 (position k).2 -
      coeffAt b (position k).1 (position k).2 at h
    rw [hk] at h
    change 0 ≤ coeffAt a i j - coeffAt b i j at h
    change 0 ≤ (a i j - b i j) + (a j i - b j i)
    by_cases hdiag : i = j
    · subst j
      simp only [coeffAt, if_true] at h
      linarith
    · simp only [coeffAt, if_neg hdiag] at h
      linarith
  have he := QuadraticCertificate.eval_nonneg_of_symmetric_coefficients
    (QuadraticCertificate.sub a b) x hx hcoeff
  rw [QuadraticCertificate.eval_sub] at he
  exact sub_nonneg.mp he
end W113Vega13.PackedMatrix

namespace W113Vega13.QuadraticCertificate
open scoped BigOperators
structure Constraint (n : ℕ) where
  form : Linear n
  strict : Bool
abbrev Context (n : ℕ) := List (Constraint n)
def Holds {n : ℕ} (c : Constraint n) (x : Fin n → ℝ) : Prop :=
  if c.strict then 0 < evalLinear c.form x else 0 ≤ evalLinear c.form x
def Valid {n : ℕ} (ctx : Context n) (x : Fin n → ℝ) : Prop :=
  ∀ c ∈ ctx, Holds c x
theorem Holds.nonneg {n : ℕ} {c : Constraint n} {x : Fin n → ℝ}
    (h : Holds c x) : 0 ≤ evalLinear c.form x := by
  cases hc : c.strict
  · simpa only [Holds, hc, Bool.false_eq_true, if_false] using h
  · exact le_of_lt (by simpa only [Holds, hc, if_true] using h)
theorem Holds.pos {n : ℕ} {c : Constraint n} {x : Fin n → ℝ}
    (h : Holds c x) (hc : c.strict = true) : 0 < evalLinear c.form x := by
  simpa only [Holds, hc, if_true] using h
def negLinear {n : ℕ} (l : Linear n) : Linear n := fun i => -l i
theorem evalLinear_neg {n : ℕ} (l : Linear n) (x : Fin n → ℝ) :
    evalLinear (negLinear l) x = -evalLinear l x := by
  simp only [evalLinear, negLinear, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
def linearCombination {n : ℕ} (ts : List (ℕ × Constraint n)) : Linear n :=
  fun i => (ts.map fun t => (t.1 : ℤ) * t.2.form i).sum
theorem evalLinear_combination {n : ℕ} (ts : List (ℕ × Constraint n)) (x : Fin n → ℝ) :
    evalLinear (linearCombination ts) x =
      (ts.map fun t => (t.1 : ℝ) * evalLinear t.2.form x).sum := by
  induction ts with
  | nil => simp only [evalLinear, linearCombination, List.map_nil, List.sum_nil,
      Int.cast_zero, zero_mul, Finset.sum_const_zero]
  | cons t ts ih =>
    have hstep : evalLinear (linearCombination (t :: ts)) x =
        (t.1 : ℝ) * evalLinear t.2.form x + evalLinear (linearCombination ts) x := by
      simp only [evalLinear, linearCombination, List.map_cons, List.sum_cons,
        Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul, mul_assoc,
        Finset.sum_add_distrib, Finset.mul_sum]
    rw [hstep, ih]
    simp only [List.map_cons, List.sum_cons]
theorem term_values_nonneg {n : ℕ} (ctx : Context n) (weights : List ℕ)
    (x : Fin n → ℝ) (hc : Valid ctx x) :
    ∀ a ∈ (weights.zip ctx).map (fun t => (t.1 : ℝ) * evalLinear t.2.form x), 0 ≤ a := by
  intro a ha
  obtain ⟨⟨k, c⟩, hkc, rfl⟩ := List.mem_map.mp ha
  exact mul_nonneg (Nat.cast_nonneg k) (hc c (List.of_mem_zip hkc).2).nonneg
def checkImplication {n : ℕ} (ctx : Context n) (weights : List ℕ)
    (target : Linear n) : Bool :=
  decide (∀ i, 0 ≤ target i - linearCombination (weights.zip ctx) i)
theorem checkImplication_sound {n : ℕ} (ctx : Context n) (weights : List ℕ)
    (target : Linear n) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : Valid ctx x) (hcheck : checkImplication ctx weights target = true) :
    0 ≤ evalLinear target x := by
  have hcoef : ∀ i, 0 ≤ target i - linearCombination (weights.zip ctx) i :=
    of_decide_eq_true hcheck
  have hl : evalLinear (linearCombination (weights.zip ctx)) x ≤ evalLinear target x := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr (sub_nonneg.mp (hcoef i))) (hx i)
  have hn : 0 ≤ evalLinear (linearCombination (weights.zip ctx)) x := by
    rw [evalLinear_combination]
    exact List.sum_nonneg (term_values_nonneg ctx weights x hc)
  exact le_trans hn hl
def checkClosure {n : ℕ} (ctx : Context n) (weights : List ℕ) : Bool :=
  decide (∀ i, linearCombination (weights.zip ctx) i ≤ 0) &&
    (weights.zip ctx).any (fun t => decide (0 < t.1) && t.2.strict)
theorem checkClosure_sound {n : ℕ} (ctx : Context n) (weights : List ℕ)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : Valid ctx x)
    (hcheck : checkClosure ctx weights = true) : False := by
  obtain ⟨hcoef', hpos'⟩ := Bool.and_eq_true_iff.mp hcheck
  have hcoef : ∀ i, linearCombination (weights.zip ctx) i ≤ 0 :=
    of_decide_eq_true hcoef'
  obtain ⟨⟨k, c⟩, hkc, hstrict⟩ := List.any_eq_true.mp hpos'
  obtain ⟨hk', hs⟩ := Bool.and_eq_true_iff.mp hstrict
  have hk : 0 < k := of_decide_eq_true hk'
  have hcv := hc c (List.of_mem_zip hkc).2
  have hn : evalLinear (linearCombination (weights.zip ctx)) x ≤ 0 := by
    unfold evalLinear
    exact Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr (hcoef i)) (hx i)
  have hterm : 0 < (k : ℝ) * evalLinear c.form x :=
    mul_pos (Nat.cast_pos.mpr hk) (hcv.pos hs)
  have hm : (k : ℝ) * evalLinear c.form x ∈
      (weights.zip ctx).map (fun t => (t.1 : ℝ) * evalLinear t.2.form x) :=
    List.mem_map.mpr ⟨(k, c), hkc, rfl⟩
  have hle := List.single_le_sum (term_values_nonneg ctx weights x hc) _ hm
  rw [evalLinear_combination] at hn
  exact (not_lt_of_ge hn) (lt_of_lt_of_le hterm hle)
inductive CaseTree (n : ℕ) (Payload : Type*) where
  | leaf (payload : Payload)
  | closed (weights : List ℕ)
  | split (form : Linear n) (nonnegative negative : CaseTree n Payload)
def checkTree {n : ℕ} {Payload : Type*}
    (leafCheck : Context n → Payload → Bool) (ctx : Context n) : CaseTree n Payload → Bool
  | .leaf payload => leafCheck ctx payload
  | .closed weights => checkClosure ctx weights
  | .split l yes no =>
      checkTree leafCheck (ctx ++ [⟨l, false⟩]) yes &&
      checkTree leafCheck (ctx ++ [⟨negLinear l, true⟩]) no
theorem checkTree_sound {n : ℕ} {Payload : Type*}
    (leafCheck : Context n → Payload → Bool) (goal : (Fin n → ℝ) → Prop)
    (leafSound : ∀ ctx payload x, (∀ i, 0 ≤ x i) → Valid ctx x →
      leafCheck ctx payload = true → goal x)
    (tree : CaseTree n Payload) (ctx : Context n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hc : Valid ctx x) (hcheck : checkTree leafCheck ctx tree = true) :
    goal x := by
  induction tree generalizing ctx with
  | leaf p => exact leafSound ctx p x hx hc hcheck
  | closed weights => exact False.elim (checkClosure_sound ctx weights x hx hc hcheck)
  | split l yes no ihY ihN =>
    obtain ⟨hY, hN⟩ := Bool.and_eq_true_iff.mp hcheck
    by_cases hl : 0 ≤ evalLinear l x
    · apply ihY (ctx ++ [⟨l, false⟩]) _ hY
      intro c hmem
      rcases List.mem_append.mp hmem with h | h
      · exact hc c h
      · have heq := List.mem_singleton.mp h
        subst c
        simpa only [Holds, Bool.false_eq_true, if_false] using hl
    · apply ihN (ctx ++ [⟨negLinear l, true⟩]) _ hN
      intro c hmem
      rcases List.mem_append.mp hmem with h | h
      · exact hc c h
      · have heq := List.mem_singleton.mp h
        subst c
        have hneg : 0 < -evalLinear l x := neg_pos.mpr (lt_of_not_ge hl)
        simpa only [Holds, if_true, evalLinear_neg] using hneg
end W113Vega13.QuadraticCertificate

namespace W113Vega13.PackedLeaf
open scoped BigOperators
theorem exists_nonnegative_of_nat_mixture {α : Type*} (ts : List (ℕ × α)) (r : α → ℝ)
    (hp : ∃ t ∈ ts, 0 < t.1)
    (hm : 0 ≤ (ts.map fun t => (t.1 : ℝ) * r t.2).sum) :
    ∃ t ∈ ts, 0 < t.1 ∧ 0 ≤ r t.2 := by
  by_contra h
  have hn (t : ℕ × α) (ht : t ∈ ts) (hp' : 0 < t.1) : r t.2 < 0 :=
    lt_of_not_ge fun hr => h ⟨t, ht, hp', hr⟩
  have hall (t : ℕ × α) (ht : t ∈ ts) : (t.1 : ℝ) * r t.2 ≤ 0 := by
    by_cases hz : t.1 = 0
    · simp only [hz, Nat.cast_zero, zero_mul, le_refl]
    · exact le_of_lt (mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))
        (hn t ht (Nat.pos_of_ne_zero hz)))
  obtain ⟨t, ht, hp'⟩ := hp
  have hs := List.sum_lt_sum (fun u : ℕ × α => (u.1 : ℝ) * r u.2)
    (fun _ : ℕ × α => (0 : ℝ)) hall
    ⟨t, ht, mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hp') (hn t ht hp')⟩
  have hz : (ts.map (fun _ : ℕ × α => (0 : ℝ))).sum = 0 := by simp
  rw [hz] at hs
  exact (not_lt_of_ge hm) hs
theorem packed_endpoint_leaf_sound (goal : Prop) (base guard bound : ℤ)
    (lhs rhs : List (ℕ × PackedMatrix.MatrixEntry))
    (hl : ∀ t ∈ lhs, PackedRadix.Correct base bound (PackedMatrix.entry t.2))
    (hr : ∀ t ∈ rhs, PackedRadix.Correct base bound (PackedMatrix.entry t.2))
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : PackedMatrix.check base guard bound lhs rhs = true)
    (hp : ∃ t ∈ lhs, 0 < t.1)
    (hgenerators : ∀ t ∈ rhs, 0 ≤ QuadraticCertificate.eval t.2.matrix x)
    (hendpoint : ∀ t ∈ lhs, 0 < t.1 → 0 ≤ QuadraticCertificate.eval t.2.matrix x → goal) :
    goal := by
  have hcmp := PackedMatrix.check_sound base guard bound lhs rhs hl hr x hx hc
  have hnon : 0 ≤ QuadraticCertificate.eval
      (QuadraticCertificate.combination (PackedMatrix.asMatrices rhs)) x := by
    apply QuadraticCertificate.eval_combination_nonneg
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact hgenerators u hu
  have hmix := le_trans hnon hcmp
  rw [QuadraticCertificate.eval_combination] at hmix
  have hm : 0 ≤ (lhs.map fun t => (t.1 : ℝ) * QuadraticCertificate.eval t.2.matrix x).sum := by
    simpa only [PackedMatrix.asMatrices, List.map_map, Function.comp_def] using hmix
  obtain ⟨t, ht, hp', hval⟩ :=
    exists_nonnegative_of_nat_mixture lhs (fun e => QuadraticCertificate.eval e.matrix x) hp hm
  exact hendpoint t ht hp' hval
def scaledLinear {n : ℕ} (d : ℕ) (l : QuadraticCertificate.Linear n) :
    QuadraticCertificate.Linear n := fun i => (d : ℤ) * l i
theorem eval_scaledLinear {n : ℕ} (d : ℕ) (l : QuadraticCertificate.Linear n)
    (x : Fin n → ℝ) :
    QuadraticCertificate.evalLinear (scaledLinear d l) x =
      (d : ℝ) * QuadraticCertificate.evalLinear l x := by
  simp only [QuadraticCertificate.evalLinear, scaledLinear, Int.cast_mul,
    Int.cast_natCast, mul_assoc, Finset.mul_sum]
theorem check_scaled_implication_sound {n : ℕ} (ctx : QuadraticCertificate.Context n)
    (weights : List ℕ) (d : ℕ) (target : QuadraticCertificate.Linear n)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : QuadraticCertificate.Valid ctx x)
    (hd : 0 < d)
    (hcheck : QuadraticCertificate.checkImplication ctx weights (scaledLinear d target) = true) :
    0 ≤ QuadraticCertificate.evalLinear target x := by
  have hs := QuadraticCertificate.checkImplication_sound ctx weights (scaledLinear d target)
    x hx hc hcheck
  rw [eval_scaledLinear] at hs
  exact nonneg_of_mul_nonneg_right hs (Nat.cast_pos.mpr hd)
end W113Vega13.PackedLeaf

namespace W113Vega13.AffineCapacity
open scoped BigOperators
open QuadraticCertificate
structure Implication (m : ℕ) where
  denominator : ℕ
  terms : List (ℕ × Fin m)
def premises {m n : ℕ} (forms : Fin m → Linear n) (c : Implication m) : Context n :=
  c.terms.map fun u => ⟨forms u.2, false⟩
def checkRow {n m : ℕ} (forms : Fin m → Linear n) (target : Linear n)
    (c : Implication m) : Bool :=
  decide (0 < c.denominator) &&
    checkImplication (premises forms c) (c.terms.map Prod.fst)
      (PackedLeaf.scaledLinear c.denominator target)
theorem checkRow_sound {n m : ℕ} (forms : Fin m → Linear n) (target : Linear n)
    (c : Implication m) (x : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hf : ∀ j, 0 ≤ evalLinear (forms j) x) (hcheck : checkRow forms target c = true) :
    0 ≤ evalLinear target x := by
  obtain ⟨hd, hrow⟩ := Bool.and_eq_true_iff.mp hcheck
  apply PackedLeaf.check_scaled_implication_sound (premises forms c) (c.terms.map Prod.fst)
    c.denominator target x hx _ (of_decide_eq_true hd) hrow
  intro z hz
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
  exact hf u.2
def basis {n : ℕ} (D : ℕ) (i : Fin n) : Linear n := fun j =>
  if j = i then (D : ℤ) else 0
def upperRow {n : ℕ} (A : Quadratic n) (D : ℕ) (i : Fin n) : Linear n := fun j =>
  basis D i j - A i j
theorem eval_basis {n : ℕ} (D : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    evalLinear (basis D i) x = (D : ℝ) * x i := by
  unfold evalLinear basis
  simp only [apply_ite, Int.cast_natCast, Int.cast_zero, ite_mul, zero_mul]
  simp
theorem eval_upperRow {n : ℕ} (A : Quadratic n) (D : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    evalLinear (upperRow A D i) x = (D : ℝ) * x i - AffineSelectors.line A x i := by
  rw [← eval_basis]
  simp only [evalLinear, upperRow, Int.cast_sub, sub_mul, Finset.sum_sub_distrib,
    AffineSelectors.line]
def checkPolicy {n m : ℕ} (forms : Fin m → Linear n) (D : ℕ) (A : Quadratic n)
    (lower upper : Fin n → Implication m) : Bool :=
  decide (0 < D) && (decide (∀ j, 2 * (∑ i, A i j) = (D : ℤ)) &&
    decide (∀ i, checkRow forms (A i) (lower i) = true ∧
      checkRow forms (upperRow A D i) (upper i) = true))
theorem checkPolicy_sound {n m : ℕ} (forms : Fin m → Linear n) (D : ℕ) (A : Quadratic n)
    (lower upper : Fin n → Implication m) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (forms j) x)
    (hcheck : checkPolicy forms D A lower upper = true) :
    0 < D ∧ (∀ j, 2 * (∑ i, A i j) = (D : ℤ)) ∧
      ∀ i, 0 ≤ AffineSelectors.line A x i ∧ AffineSelectors.line A x i ≤ (D : ℝ) * x i := by
  obtain ⟨hd, rest⟩ := Bool.and_eq_true_iff.mp hcheck
  obtain ⟨hc, hr⟩ := Bool.and_eq_true_iff.mp rest
  refine ⟨of_decide_eq_true hd, of_decide_eq_true hc, ?_⟩
  intro i
  obtain ⟨hl, hu⟩ := (of_decide_eq_true hr) i
  have hlo := checkRow_sound forms (A i) (lower i) x hx hf hl
  have hup := checkRow_sound forms (upperRow A D i) (upper i) x hx hf hu
  rw [eval_upperRow] at hup
  exact ⟨hlo, sub_nonneg.mp hup⟩
end W113Vega13.AffineCapacity

namespace W113Vega13.AffineCodec
open QuadraticCertificate AffineCapacity
abbrev Reader := StateT (List ℕ) Option
def reject {α : Type} : Reader α := fun _ => none
def readU : List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | b :: bs =>
    if b < 128 then some (b, bs)
    else if b < 256 then do
      let (tailValue, rest) ← readU bs
      return (b - 128 + 128 * tailValue, rest)
    else none
def unzigzag (n : ℕ) : ℤ :=
  if n % 2 = 0 then (n / 2 : ℕ) else -((n / 2 + 1 : ℕ) : ℤ)
def readZ : Reader ℤ := do return unzigzag (← readU)
def repeatRead {α : Type} (r : Reader α) : ℕ → Reader (List α)
  | 0 => pure []
  | n + 1 => do
      let a ← r
      return a :: (← repeatRead r n)
def readVector : Reader (Linear 13) := do
  let mask ← readU
  if mask ≥ 8192 then return ← reject
  let coeffs ← (List.finRange 13).mapM fun i =>
    if mask.testBit i.val then readZ else pure 0
  return fun i => coeffs.getD i.val 0
def readTerm (m : ℕ) : Reader (ℕ × Fin m) := do
  let i ← readU
  let q ← readU
  if hi : i < m then
    if 0 < q then return (q, ⟨i, hi⟩) else reject
  else reject
def readImplication (m : ℕ) : Reader (Implication m) := do
  let code ← readU
  let d ← if code % 2 = 1 then readU else pure 1
  if d = 0 then return ← reject
  let ts ← repeatRead (readTerm m) (code / 2)
  return ⟨d, ts⟩
def numerator {m : ℕ} (forms : Fin m → Linear 13) (c : Implication m) : Linear 13 :=
  fun i => (c.terms.map fun t => (t.1 : ℤ) * forms t.2 i).sum
structure Row (m : ℕ) where
  coefficients : Linear 13
  lower : Implication m
  upper : Implication m
def emptyRow (m : ℕ) : Row m := ⟨fun _ => 0, ⟨1, []⟩, ⟨1, []⟩⟩
def diagonalProof {m : ℕ} (i : Fin m) (k : ℕ) : Implication m :=
  ⟨1, if k = 0 then [] else [(k, i)]⟩
def diagonalRow (m D : ℕ) (i : Fin 13) (z : ℕ) : Reader (Row m) := do
  if hi : i.val < m then
    if z ≤ D then
      return ⟨basis z i, diagonalProof ⟨i.val, hi⟩ z, diagonalProof ⟨i.val, hi⟩ (D-z)⟩
    else reject
  else reject
def readRow {m : ℕ} (forms : Fin m → Linear 13) (D : ℕ) (i : Fin 13) : Reader (Row m) := do
  match ← readU with
  | 0 => diagonalRow m D i 0
  | 1 => diagonalRow m D i D
  | 2 => diagonalRow m D i (← readU)
  | 3 =>
      let low ← readImplication m
      let up ← readImplication m
      let lo := numerator forms low
      let hi := numerator forms up
      let row : Linear 13 := fun j => lo j / (low.denominator : ℤ)
      if (∀ j, lo j % (low.denominator : ℤ) = 0) ∧
          (∀ j, hi j = (up.denominator : ℤ) * (basis D i j - row j)) then
        return ⟨row, low, up⟩
      else reject
  | _ => reject
structure Policy (m : ℕ) where
  denominator : ℕ
  weight : ℕ
  matrix : Quadratic 13
  lower : Fin 13 → Implication m
  upper : Fin 13 → Implication m
def readPolicy {m : ℕ} (forms : Fin m → Linear 13) : Reader (Policy m) := do
  let D ← readU
  let a ← readU
  if D = 0 ∨ a = 0 then return ← reject
  let rows ← (List.finRange 13).mapM (readRow forms D)
  let row := fun (i : Fin 13) => rows.getD i.val (emptyRow m)
  return ⟨D, a, fun i => (row i).coefficients, fun i => (row i).lower, fun i => (row i).upper⟩
def checkDecoded {m : ℕ} (forms : Fin m → Linear 13) (p : Policy m) : Bool :=
  decide (0 < p.weight) && checkPolicy forms p.denominator p.matrix p.lower p.upper
theorem checkDecoded_sound {m : ℕ} (forms : Fin m → Linear 13) (p : Policy m)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (forms j) x)
    (h : checkDecoded forms p = true) :
    0 < p.weight ∧ 0 < p.denominator ∧ (∀ j, 2 * (∑ i, p.matrix i j) = (p.denominator : ℤ)) ∧
      ∀ i, 0 ≤ AffineSelectors.line p.matrix x i ∧
        AffineSelectors.line p.matrix x i ≤ (p.denominator : ℝ) * x i := by
  obtain ⟨ha, hc⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true ha, checkPolicy_sound forms p.denominator p.matrix p.lower p.upper x hx hf hc⟩
example : readU [194, 243, 93, 11] = some (1538498, [11]) := by decide
example : readU [255] = none := by decide
example : readU [283] = none := by decide
example : readZ [3, 17] = some (-2, [17]) := by decide
example : ((readVector [5, 4, 5, 99]).map fun p => (p.1 0, p.1 1, p.1 2, p.2)) =
    some (2, 0, -3, [99]) := by decide
example : (readImplication 3 [3, 0, 0, 2]).isNone := by decide
example : (readImplication 3 [2, 3, 1]).isNone := by decide
example : (readImplication 3 [2, 0, 0]).isNone := by decide
end W113Vega13.AffineCodec

namespace W113Vega13.AffineClosure
open scoped BigOperators
open QuadraticCertificate AffineCapacity
inductive Kind where
  | negativeTotal
  | strictPositiveZero
  deriving DecidableEq
def total {n : ℕ} : Constraint n := ⟨fun _ => 1, true⟩
theorem total_holds {n : ℕ} (x : Fin n → ℝ) (hs : (∑ i, x i) = 1) :
    Holds total x := by
  simp only [Holds, total, if_true, evalLinear, Int.cast_one, one_mul, hs, zero_lt_one]
def withTotal {n : ℕ} (ctx : Context n) : Context n := total :: ctx
def cited {n : ℕ} (ctx : Context n) (c : Implication (withTotal ctx).length) :
    List (ℕ × Constraint n) :=
  c.terms.map fun t => (t.1, (withTotal ctx).get t.2)
def uses {n : ℕ} (ctx : Context n) (kind : Kind) (c : Implication (withTotal ctx).length) :
    List (ℕ × Constraint n) :=
  match kind with
  | .negativeTotal => (c.denominator, total) :: cited ctx c
  | .strictPositiveZero => cited ctx c
def check {n : ℕ} (ctx : Context n) (kind : Kind) (c : Implication (withTotal ctx).length) : Bool :=
  let u := uses ctx kind c
  decide (0 < c.denominator) && QuadraticCertificate.checkClosure (u.map Prod.snd) (u.map Prod.fst)
theorem checkClosure_sound {n : ℕ} (ctx : Context n) (kind : Kind)
    (c : Implication (withTotal ctx).length) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : (∑ i, x i) = 1) (hctx : Valid ctx x)
    (hcheck : check ctx kind c = true) : False := by
  obtain ⟨_, hclose⟩ := Bool.and_eq_true_iff.mp hcheck
  have hT := total_holds x hs
  have hwith : Valid (withTotal ctx) x := by
    intro a ha
    rcases List.mem_cons.mp ha with h | h
    · subst a; exact hT
    · exact hctx a h
  have hcit (t) (ht : t ∈ cited ctx c) : Holds t.2 x := by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
    exact hwith _ (List.get_mem ..)
  have hu (t) (ht : t ∈ uses ctx kind c) : Holds t.2 x := by
    cases kind with
    | negativeTotal =>
      rcases List.mem_cons.mp ht with h | h
      · subst t; exact hT
      · exact hcit t h
    | strictPositiveZero => exact hcit t ht
  apply QuadraticCertificate.checkClosure_sound _ _ x hx _ hclose
  intro a ha
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
  exact hu t ht
def readClosure {n : ℕ} (ctx : Context n) :
    AffineCodec.Reader (Kind × Implication (withTotal ctx).length) := do
  match ← AffineCodec.readU with
  | 0 => return (.negativeTotal, ← AffineCodec.readImplication _)
  | 1 => return (.strictPositiveZero, ← AffineCodec.readImplication _)
  | _ => AffineCodec.reject
def same {n : ℕ} (a b : Linear n) : Bool := decide (∀ i, a i = b i)
def strengthen {n : ℕ} (a b : Constraint n) : Constraint n :=
  ⟨a.form, a.strict || b.strict⟩
theorem strengthen_holds {n : ℕ} (a b : Constraint n) (x : Fin n → ℝ)
    (eqf : ∀ i, a.form i = b.form i) (ha : Holds a x) (hb : Holds b x) :
    Holds (strengthen a b) x := by
  have he := funext eqf
  unfold Holds at *
  rw [← he] at hb
  cases e1 : a.strict <;> cases e2 : b.strict <;> simp_all only [strengthen,
    Bool.false_or, Bool.true_or, Bool.false_eq_true, if_false, if_true]
def mergeForm {n : ℕ} (d : Constraint n) : Context n → Context n
  | [] => [d]
  | c :: cs => if same c.form d.form then strengthen c d :: cs else c :: mergeForm d cs
theorem merge_valid {n : ℕ} (d : Constraint n) (x : Fin n → ℝ) (hd : Holds d x) :
    ∀ ctx, Valid ctx x → Valid (mergeForm d ctx) x := by
  intro ctx
  induction ctx with
  | nil =>
    intro hc a ha
    have he := List.mem_singleton.mp ha
    subst a; exact hd
  | cons c cs ih =>
    intro hc a ha
    have hhead := hc c (List.mem_cons_self ..)
    have htail : Valid cs x := fun z hz => hc z (List.mem_cons_of_mem _ hz)
    rw [mergeForm] at ha
    split_ifs at ha with h
    · rcases List.mem_cons.mp ha with he | ht
      · subst a; exact strengthen_holds c d x (of_decide_eq_true h) hhead hd
      · exact htail _ ht
    · rcases List.mem_cons.mp ha with he | ht
      · subst a; exact hhead
      · exact ih htail a ht
def pushAfter {n : ℕ} (baseCount : ℕ) (ctx : Context n) (d : Constraint n) : Context n :=
  ctx.take baseCount ++ mergeForm d (ctx.drop baseCount)
theorem push_valid {n : ℕ} (baseCount : ℕ) (ctx : Context n) (d : Constraint n)
    (x : Fin n → ℝ) (hc : Valid ctx x) (hd : Holds d x) :
    Valid (pushAfter baseCount ctx d) x := by
  intro z hz
  rcases List.mem_append.mp hz with hp | hm
  · exact hc z (List.mem_of_mem_take hp)
  · exact merge_valid d x hd _ (fun a ha => hc a (List.mem_of_mem_drop ha)) z hm
def positive {n : ℕ} (ctx : Context n) (l : Linear n) := pushAfter 38 ctx ⟨l, false⟩
def negative {n : ℕ} (ctx : Context n) (l : Linear n) := pushAfter 38 ctx ⟨negLinear l, true⟩
theorem wireSplit {n : ℕ} (ctx : Context n) (l : Linear n) (x : Fin n → ℝ)
    (hc : Valid ctx x) : Valid (positive ctx l) x ∨ Valid (negative ctx l) x := by
  by_cases h : 0 ≤ evalLinear l x
  · left
    apply push_valid 38 ctx _ x hc
    exact h
  · right
    apply push_valid 38 ctx _ x hc
    simpa only [Holds, if_true, evalLinear_neg] using neg_pos.mpr (lt_of_not_ge h)
example : (readClosure ([] : Context 1) [2]).isNone := by decide
end W113Vega13.AffineClosure

namespace W113Vega13.FlatCases
open QuadraticCertificate
open scoped BigOperators
def masks : Fin 13 → ℕ := ![300,312,593,579,1158,3139,4268,2384,4739,3340,4656,4768,3392]
def base : Fin 38 → Linear 13 := ![![1,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0,0,0,0,0,0],![0,0,0,0,1,0,0,0,0,0,0,0,0],![0,0,0,0,0,1,0,0,0,0,0,0,0],![0,0,0,0,0,0,1,0,0,0,0,0,0],![0,0,0,0,0,0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,0,1,0,0,0,0],![0,0,0,0,0,0,0,0,0,1,0,0,0],![0,0,0,0,0,0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,0,0,0,0,0,1],![2,2,-3,-3,2,-3,2,2,-3,2,2,2,2],![2,2,2,-3,-3,-3,2,2,-3,2,2,2,2],![-3,-3,2,2,2,2,-3,2,2,-3,2,2,2],![-3,2,2,2,-3,2,-3,2,2,-3,2,2,2],![-3,-3,2,2,2,2,2,-3,2,2,-3,2,2],![2,-3,-3,2,2,2,2,-3,2,2,-3,2,2],![2,2,-3,-3,2,2,2,-3,2,2,-3,2,2],![-3,2,2,2,-3,2,-3,2,2,2,2,-3,2],![2,2,2,-3,-3,2,2,2,-3,2,2,-3,2],![2,2,2,2,-3,2,-3,2,-3,2,2,-3,2],![2,-3,-3,2,2,2,2,2,2,2,-3,-3,2],![-3,-3,2,2,2,2,-3,2,2,2,-3,-3,2],![2,2,-3,-3,2,2,2,2,-3,2,-3,-3,2],![2,2,2,2,2,2,-3,2,-3,2,-3,-3,2],![2,2,2,-3,-3,-3,2,2,2,2,2,2,-3],![2,-3,-3,2,2,2,2,-3,2,2,2,2,-3],![2,2,-3,-3,2,-3,2,-3,2,2,2,2,-3],![-3,2,2,2,-3,2,2,2,2,-3,2,2,-3],![2,2,2,2,-3,-3,2,2,2,-3,2,2,-3],![-3,-3,2,2,2,2,2,-3,2,-3,2,2,-3],![2,2,2,2,2,-3,2,-3,2,-3,2,2,-3],![0,0,0,0,0,1,-1,0,0,0,0,0,0],![0,0,0,0,0,1,0,0,-1,0,0,0,0],![0,0,0,0,0,0,0,0,1,-1,0,0,0],![-1,-1,-1,-1,-1,1,1,1,1,1,1,1,1]]
def strict : Fin 38 → Bool := ![false,false,false,false,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false]
def low : Fin 5 → Linear 13 := ![![-39,-39,11,11,11,11,11,11,11,11,11,11,11],![-39,11,11,11,-39,11,11,11,11,11,11,11,11],![11,-39,-39,11,11,11,11,11,11,11,11,11,11],![11,11,-39,-39,11,11,11,11,11,11,11,11,11],![11,11,11,-39,-39,11,11,11,11,11,11,11,11]]
def high : Fin 5 → Linear 13 := ![![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1],![-1,1,1,1,-1,1,-1,1,1,-1,1,-1,-1],![1,-1,-1,1,1,1,1,-1,1,1,-1,-1,-1],![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,-1],![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,-1]]
def graph (i j : Fin 13) : Prop := (masks i).testBit j.val = true
instance : DecidableRel graph := fun _ _ => inferInstanceAs (Decidable (_ = true))
def goal (x : Fin 13 → ℝ) : Prop :=
  ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1 / 2 ∧
    25 * AffineSelectors.energy graph s ≤ 1
def bit (cell : ℕ) (i : Fin 5) := cell.testBit (4-i.val)
def region (b : Bool) (i : Fin 5) := if b then high i else low i
def roots (cell : ℕ) (strong : Bool) : Context 13 :=
  ((List.finRange 38).map (fun i => ⟨base i,strict i⟩) ++
    (List.finRange 5).map (fun i => ⟨region (bit cell i) i,false⟩)) ++
    (if strong then ((List.finRange 5).filter (bit cell)).map
      (fun i => ⟨negLinear (low i),false⟩) else [])
def form (ctx : Context 13) (i : Fin ctx.length) : Linear 13 := (ctx.get i).form
theorem form_nonneg {ctx : Context 13} (x : Fin 13 → ℝ) (hc : Valid ctx x)
    (i : Fin ctx.length) : 0 ≤ evalLinear (form ctx i) x := (hc _ (List.get_mem ..)).nonneg
end W113Vega13.FlatCases

namespace W113Vega13
open scoped BigOperators
theorem fill_one_vertex
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x) (hirrefl : ∀ x, ¬ R x x)
    (w : V → ℝ) (hw0 : ∀ z, 0 ≤ w z)
    (F : Finset V) (v : V) (hvF : v ∉ F) (m : ℝ)
    (hF_le : (∑ x ∈ F, w x) ≤ m)
    (hFv_ge : m ≤ (∑ x ∈ F, w x) + w v) :
    ∃ s : V → ℝ,
      (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = m ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) =
        (∑ x ∈ F, ∑ y ∈ F, if R x y then w x * w y else 0) +
        2 * (m - ∑ x ∈ F, w x) * (∑ x ∈ F, if R x v then w x else 0) := by
  let r : ℝ := m - ∑ x ∈ F, w x
  have hr0 : 0 ≤ r := sub_nonneg.mpr hF_le
  have hr_le : r ≤ w v := by dsimp only [r]; linarith
  let s : V → ℝ := fun z => if z ∈ F then w z else if z = v then r else 0
  refine ⟨s, ?_, ?_, ?_⟩
  · intro z
    dsimp only [s]
    split_ifs
    · exact ⟨hw0 z, le_refl _⟩
    · subst z; exact ⟨hr0, hr_le⟩
    · exact ⟨le_refl 0, hw0 z⟩
  · have hsupp : ∑ z, s z = ∑ z ∈ insert v F, s z := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
      simp only [Finset.mem_insert, not_or] at hz
      simp only [s, if_neg hz.2, if_neg hz.1]
    rw [hsupp, Finset.sum_insert hvF]
    have hsv : s v = r := by simp only [s, if_neg hvF, ite_true]
    have hsF : ∑ z ∈ F, s z = ∑ z ∈ F, w z :=
      Finset.sum_congr rfl fun z hz => by simp only [s, if_pos hz]
    rw [hsv, hsF]
    dsimp only [r]
    ring
  · have hsupp_xy : (∑ x, ∑ y, if R x y then s x * s y else 0) =
        ∑ x ∈ insert v F, ∑ y ∈ insert v F, if R x y then s x * s y else 0 := by
      symm
      refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ ?_
      · intro x hx
        have hx' : x ≠ v ∧ x ∉ F := by
          simpa [Finset.mem_sdiff, Finset.mem_insert, not_or] using hx
        refine Finset.sum_eq_zero fun y _ => by
          simp only [s, if_neg hx'.2, if_neg hx'.1, zero_mul, ite_self]
      · intro x _
        refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
        simp only [Finset.mem_insert, not_or] at hy
        simp only [s, if_neg hy.2, if_neg hy.1, mul_zero, ite_self]
    rw [hsupp_xy, Finset.sum_insert hvF]
    simp_rw [Finset.sum_insert hvF]
    rw [Finset.sum_add_distrib, if_neg (hirrefl v), zero_add]
    have hFF : (∑ x ∈ F, ∑ y ∈ F, if R x y then s x * s y else 0) =
        ∑ x ∈ F, ∑ y ∈ F, if R x y then w x * w y else 0 :=
      Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by
        simp only [s, if_pos hx, if_pos hy]
    have hFv : (∑ x ∈ F, if R x v then s x * s v else 0) =
        r * (∑ x ∈ F, if R x v then w x else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [s, if_pos hx, if_neg hvF, ite_true]
      split_ifs <;> ring
    have hvF' : (∑ x ∈ F, if R v x then s v * s x else 0) =
        r * (∑ x ∈ F, if R x v then w x else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [hsymm v x, s, if_pos hx, if_neg hvF, ite_true]
      split_ifs <;> ring
    rw [hFF, hFv, hvF']
    dsimp only [r]
    ring
theorem sparse_half_of_full_set_and_one_vertex
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x) (hirrefl : ∀ x, ¬ R x x)
    (w : V → ℝ) (hw0 : ∀ z, 0 ≤ w z)
    (F : Finset V) (v : V) (hvF : v ∉ F)
    (hF_le : (∑ x ∈ F, w x) ≤ 1 / 2)
    (hFv_ge : 1 / 2 ≤ (∑ x ∈ F, w x) + w v)
    (hcost : 25 * ((∑ x ∈ F, ∑ y ∈ F, if R x y then w x * w y else 0) +
      2 * (1 / 2 - ∑ x ∈ F, w x) * (∑ x ∈ F, if R x v then w x else 0)) ≤ 1) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 1 := by
  obtain ⟨s, hs0, hsm, hsQ⟩ :=
    fill_one_vertex R hsymm hirrefl w hw0 F v hvF (1 / 2) hF_le hFv_ge
  refine ⟨s, hs0, hsm, ?_⟩
  rw [hsQ]
  exact hcost
theorem sparse_half_of_homogeneous_certificate
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x) (hirrefl : ∀ x, ¬ R x x)
    (w : V → ℝ) (hw0 : ∀ z, 0 ≤ w z) (hwsum : (∑ z, w z) = 1)
    (F : Finset V) (v : V) (hvF : v ∉ F)
    (hA : 0 ≤ (∑ z, w z) - 2 * (∑ x ∈ F, w x))
    (hB : 0 ≤ 2 * ((∑ x ∈ F, w x) + w v) - (∑ z, w z))
    (hP : 0 ≤ (∑ z, w z) ^ 2 -
      25 * ((∑ x ∈ F, ∑ y ∈ F, if R x y then w x * w y else 0) +
        2 * ((∑ z, w z) / 2 - ∑ x ∈ F, w x) *
          (∑ x ∈ F, if R x v then w x else 0))) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 1 := by
  refine sparse_half_of_full_set_and_one_vertex R hsymm hirrefl w hw0 F v hvF ?_ ?_ ?_
  · rw [hwsum] at hA
    linarith
  · rw [hwsum] at hB
    linarith
  · simpa only [hwsum, one_pow] using (sub_nonneg.mp hP)
end W113Vega13
namespace W113Vega13
open scoped BigOperators
abbrev Vertex := Fin 5 ⊕ Fin 8
abbrev p (i : Fin 5) : Vertex := Sum.inl i
abbrev t (i : Fin 8) : Vertex := Sum.inr i
def Adj (x y : Vertex) : Prop :=
  match x, y with
  | Sum.inl p, Sum.inl q =>
      2 ≤ (q.val + 5 - p.val) % 5 ∧ (q.val + 5 - p.val) % 5 ≤ 3
  | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
      ((t.val = 0 ∨ t.val = 3) ∧ p.val < 2) ∨
      ((t.val = 4 ∨ t.val = 1) ∧ 2 ≤ p.val ∧ p.val < 4) ∨
      ((t.val = 2 ∨ t.val = 5) ∧ 4 ≤ p.val)
  | Sum.inr t₁, Sum.inr t₂ =>
      (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
      (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
      (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
      (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
      (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
instance instDecidableAdj : DecidableRel Adj := fun x y => by
  cases x <;> cases y <;> unfold Adj <;> infer_instance
theorem adj_symm (x y : Vertex) : Adj x y ↔ Adj y x := by
  revert x y
  decide
theorem adj_irrefl (x : Vertex) : ¬ Adj x x := by
  revert x
  decide
def independentSet (k : Fin 21) : Finset Vertex :=
  match k.val with
  | 0 => {p 2, p 3, t 0, t 3}
  | 1 => {p 3, p 4, t 0, t 3}
  | 2 => {p 0, p 1, t 1, t 4}
  | 3 => {p 0, p 4, t 1, t 4}
  | 4 => {p 0, p 1, t 2, t 5}
  | 5 => {p 1, p 2, t 2, t 5}
  | 6 => {p 2, p 3, t 2, t 5}
  | 7 => {p 0, p 4, t 1, t 6}
  | 8 => {p 3, p 4, t 3, t 6}
  | 9 => {p 4, t 1, t 3, t 6}
  | 10 => {p 1, p 2, t 5, t 6}
  | 11 => {p 0, p 1, t 1, t 5, t 6}
  | 12 => {p 2, p 3, t 3, t 5, t 6}
  | 13 => {t 1, t 3, t 5, t 6}
  | 14 => {p 3, p 4, t 0, t 7}
  | 15 => {p 1, p 2, t 2, t 7}
  | 16 => {p 2, p 3, t 0, t 2, t 7}
  | 17 => {p 0, p 4, t 4, t 7}
  | 18 => {p 4, t 0, t 4, t 7}
  | 19 => {p 0, p 1, t 2, t 4, t 7}
  | _ => {t 0, t 2, t 4, t 7}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem independentSet_independent (k : Fin 21) :
    ∀ x ∈ independentSet k, ∀ y ∈ independentSet k, ¬ Adj x y := by
  revert k
  decide
theorem independent_form_pos (w : Vertex → ℝ) (hwsum : (∑ z, w z) = 1)
    (hI : ∀ I : Finset Vertex,
      (∀ x ∈ I, ∀ y ∈ I, ¬ Adj x y) → (∑ z ∈ I, w z) < 2 / 5)
    (k : Fin 21) :
    0 < 2 * (∑ z, w z) - 5 * (∑ z ∈ independentSet k, w z) := by
  have hk := hI (independentSet k) (independentSet_independent k)
  rw [hwsum]
  linarith
theorem independent_form_nonneg (w : Vertex → ℝ) (hwsum : (∑ z, w z) = 1)
    (hI : ∀ I : Finset Vertex,
      (∀ x ∈ I, ∀ y ∈ I, ¬ Adj x y) → (∑ z ∈ I, w z) < 2 / 5)
    (k : Fin 21) :
    0 ≤ 2 * (∑ z, w z) - 5 * (∑ z ∈ independentSet k, w z) :=
  le_of_lt (independent_form_pos w hwsum hI k)
theorem pentagon_light_nonneg (w : Vertex → ℝ) (hwsum : (∑ z, w z) = 1)
    (hP : (∑ i : Fin 5, w (p i)) ≤ 1 / 2) :
    0 ≤ (∑ z, w z) - 2 * (∑ i : Fin 5, w (p i)) := by
  rw [hwsum]
  linarith
theorem sum_weights (w : Vertex → ℝ) :
    (∑ z, w z) =
      w (p 0) + w (p 1) + w (p 2) + w (p 3) + w (p 4) +
      w (t 0) + w (t 1) + w (t 2) + w (t 3) + w (t 4) +
      w (t 5) + w (t 6) + w (t 7) := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_succ]
  ring
end W113Vega13
namespace W113Vega13
open scoped BigOperators
theorem crown_quadratic_identity
    {V : Type*} [Fintype V]
    (R : V → V → Prop) [DecidableRel R]
    (f g h : V → ℝ)
    (hz : ∀ x y, R x y →
      f x * f y = 0 ∧ f x * g y = 0 ∧ f x * h y = 0 ∧
      g x * f y = 0 ∧ h x * f y = 0 ∧ g x * g y = 0 ∧ h x * h y = 0)
    (a : ℝ) :
    (∑ x, ∑ y, if R x y then
      (f x + a * g x + a * h x) * (f y + a * g y + a * h y) else 0) =
      a ^ 2 * (∑ x, ∑ y, if R x y then (g x + h x) * (g y + h y) else 0) := by
  have hp (x y : V) :
      (if R x y then
        (f x + a * g x + a * h x) * (f y + a * g y + a * h y) else 0) =
        a ^ 2 * (if R x y then (g x + h x) * (g y + h y) else 0) := by
    by_cases hxy : R x y
    · rw [if_pos hxy, if_pos hxy]
      obtain ⟨hff, hfg, hfh, hgf, hhf, _, _⟩ := hz x y hxy
      calc
        _ = f x * f y + a * (f x * g y) + a * (f x * h y) +
            a * (g x * f y) + a * (h x * f y) +
            a ^ 2 * ((g x + h x) * (g y + h y)) := by ring
        _ = _ := by rw [hff, hfg, hfh, hgf, hhf]; ring
    · simp only [if_neg hxy, mul_zero]
  calc
    _ = ∑ x, ∑ y, a ^ 2 * (if R x y then (g x + h x) * (g y + h y) else 0) :=
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hp x y
    _ = _ := by simp only [Finset.mul_sum]
theorem crown_quadratic_bound
    {V : Type*} [Fintype V]
    (R : V → V → Prop) [DecidableRel R]
    (f g h : V → ℝ) (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x)
    (hz : ∀ x y, R x y →
      f x * f y = 0 ∧ f x * g y = 0 ∧ f x * h y = 0 ∧
      g x * f y = 0 ∧ h x * f y = 0 ∧ g x * g y = 0 ∧ h x * h y = 0)
    (a : ℝ) :
    (∑ x, ∑ y, if R x y then
      (f x + a * g x + a * h x) * (f y + a * g y + a * h y) else 0) ≤
      2 * a ^ 2 * (∑ x, g x) * (∑ x, h x) := by
  have hp (x y : V) :
      (if R x y then
        (f x + a * g x + a * h x) * (f y + a * g y + a * h y) else 0) ≤
        a ^ 2 * (g x * h y + h x * g y) := by
    by_cases hxy : R x y
    · rw [if_pos hxy]
      obtain ⟨hff, hfg, hfh, hgf, hhf, hgg, hhh⟩ := hz x y hxy
      have heq : (f x + a * g x + a * h x) * (f y + a * g y + a * h y) =
          f x * f y + a * (f x * g y) + a * (f x * h y) +
          a * (g x * f y) + a * (h x * f y) + a ^ 2 * (g x * g y) +
          a ^ 2 * (h x * h y) + a ^ 2 * (g x * h y + h x * g y) := by ring
      rw [heq, hff, hfg, hfh, hgf, hhf, hgg, hhh]
      simp
    · rw [if_neg hxy]
      exact mul_nonneg (sq_nonneg a)
        (add_nonneg (mul_nonneg (hg x) (hh y)) (mul_nonneg (hh x) (hg y)))
  calc
    _ ≤ ∑ x, ∑ y, a ^ 2 * (g x * h y + h x * g y) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hp x y
    _ = a ^ 2 * ((∑ x, g x) * (∑ y, h y) + (∑ x, h x) * (∑ y, g y)) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1 <;> rw [Finset.sum_comm]
    _ = _ := by ring
theorem scaled_crown_functions
    {V : Type*} [Fintype V]
    (R : V → V → Prop) [DecidableRel R]
    (w f g h : V → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x)
    (hdom : ∀ x, f x + g x + h x ≤ w x)
    (hz : ∀ x y, R x y →
      f x * f y = 0 ∧ f x * g y = 0 ∧ f x * h y = 0 ∧
      g x * f y = 0 ∧ h x * f y = 0 ∧ g x * g y = 0 ∧ h x * h y = 0)
    (hcore : (∑ x, f x) ≤ 1 / 2)
    (hcover : 1 / 2 ≤ (∑ x, f x) + (∑ x, g x) + (∑ x, h x)) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) ≤
        (1 / 2 - ∑ x, f x) ^ 2 / 2 ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) =
        ((1 / 2 - ∑ x, f x) / ((∑ x, g x) + (∑ x, h x))) ^ 2 *
          (∑ x, ∑ y, if R x y then (g x + h x) * (g y + h y) else 0) := by
  let u : ℝ := ∑ x, f x
  let b : ℝ := ∑ x, g x
  let c : ℝ := ∑ x, h x
  let z : ℝ := b + c
  let r : ℝ := 1 / 2 - u
  let a : ℝ := r / z
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun x _ => hg x
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun x _ => hh x
  have hz0 : 0 ≤ z := add_nonneg hb0 hc0
  have hr0 : 0 ≤ r := sub_nonneg.mpr hcore
  have hrz : r ≤ z := by dsimp only [r, z, u, b, c]; linarith
  have ha0 : 0 ≤ a := div_nonneg hr0 hz0
  have ha1 : a ≤ 1 := by
    by_cases hz' : z = 0
    · simp [a, hz']
    · exact (div_le_one (lt_of_le_of_ne hz0 (Ne.symm hz'))).mpr hrz
  have haz : a * z = r := by
    by_cases hz' : z = 0
    · have hr' : r = 0 := le_antisymm (by simpa [hz'] using hrz) hr0
      simp [a, hz', hr']
    · exact div_mul_cancel₀ r hz'
  let s : V → ℝ := fun x => f x + a * g x + a * h x
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · intro x
    have hag : a * g x ≤ g x := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ha1 (hg x)
    have hah : a * h x ≤ h x := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ha1 (hh x)
    refine ⟨add_nonneg (add_nonneg (hf x) (mul_nonneg ha0 (hg x)))
      (mul_nonneg ha0 (hh x)), ?_⟩
    exact le_trans (add_le_add (add_le_add (le_refl (f x)) hag) hah) (hdom x)
  · have hsum : (∑ x, s x) = u + a * b + a * c := by
      simp only [s, u, b, c, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsum]
    dsimp only [z, r] at haz
    nlinarith only [haz]
  · have hquad := crown_quadratic_bound R f g h hg hh hz a
    change (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 2 * a ^ 2 * b * c at hquad
    have hbc : 2 * b * c ≤ (b + c) ^ 2 / 2 := by nlinarith [sq_nonneg (b - c)]
    calc
      _ ≤ 2 * a ^ 2 * b * c := hquad
      _ ≤ a ^ 2 * z ^ 2 / 2 := by
        have hm := mul_le_mul_of_nonneg_left hbc (sq_nonneg a)
        dsimp only [z]
        nlinarith only [hm]
      _ = (a * z) ^ 2 / 2 := by ring
      _ = r ^ 2 / 2 := by rw [haz]
      _ = _ := rfl
  · exact crown_quadratic_identity R f g h hz a
def restrictWeights {V : Type*} [DecidableEq V] (F : Finset V) (w : V → ℝ) : V → ℝ :=
  fun x => if x ∈ F then w x else 0
theorem restrictWeights_nonneg {V : Type*} [DecidableEq V]
    (F : Finset V) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (x : V) :
    0 ≤ restrictWeights F w x := by
  unfold restrictWeights
  split_ifs <;> first | exact hw x | exact le_refl 0
theorem restrictWeights_sum {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset V) (w : V → ℝ) :
    (∑ x, restrictWeights F w x) = ∑ x ∈ F, w x := by
  calc
    _ = ∑ x ∈ F, restrictWeights F w x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      simp only [restrictWeights, if_neg hx]
    _ = _ := Finset.sum_congr rfl fun x hx => by simp only [restrictWeights, if_pos hx]
theorem restrictWeights_mul_zero {V : Type*} [DecidableEq V]
    (R : V → V → Prop) (F G : Finset V)
    (hFG : ∀ x ∈ F, ∀ y ∈ G, ¬ R x y) (w : V → ℝ)
    (x y : V) (hxy : R x y) :
    restrictWeights F w x * restrictWeights G w y = 0 := by
  by_cases hx : x ∈ F
  · by_cases hy : y ∈ G
    · exact False.elim (hFG x hx y hy hxy)
    · simp only [restrictWeights, if_neg hy, mul_zero]
  · simp only [restrictWeights, if_neg hx, zero_mul]
theorem scaled_crown
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (I A B : Finset V)
    (hIA : Disjoint I A) (hIB : Disjoint I B) (hAB : Disjoint A B)
    (hI : ∀ x ∈ I, ∀ y ∈ I ∪ A ∪ B, ¬ R x y)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ R x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ R x y)
    (hcore : (∑ x ∈ I, w x) ≤ 1 / 2)
    (hcover : 1 / 2 ≤ (∑ x ∈ I, w x) + (∑ x ∈ A, w x) + (∑ x ∈ B, w x)) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) ≤
        (1 / 2 - ∑ x ∈ I, w x) ^ 2 / 2 ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) =
        ((1 / 2 - ∑ x ∈ I, w x) / ((∑ x ∈ A, w x) + (∑ x ∈ B, w x))) ^ 2 *
          (∑ x, ∑ y, if R x y then
            (restrictWeights A w x + restrictWeights B w x) *
            (restrictWeights A w y + restrictWeights B w y) else 0) := by
  have hII' : ∀ x ∈ I, ∀ y ∈ I, ¬ R x y := by
    intro x hx y hy
    exact hI x hx y (by simp only [Finset.mem_union]; exact Or.inl (Or.inl hy))
  have hIA' : ∀ x ∈ I, ∀ y ∈ A, ¬ R x y := by
    intro x hx y hy
    exact hI x hx y (by simp only [Finset.mem_union]; exact Or.inl (Or.inr hy))
  have hIB' : ∀ x ∈ I, ∀ y ∈ B, ¬ R x y := by
    intro x hx y hy
    exact hI x hx y (by simp only [Finset.mem_union]; exact Or.inr hy)
  have hAI' : ∀ x ∈ A, ∀ y ∈ I, ¬ R x y := by
    intro x hx y hy hxy
    exact hIA' y hy x hx ((hsymm x y).mp hxy)
  have hBI' : ∀ x ∈ B, ∀ y ∈ I, ¬ R x y := by
    intro x hx y hy hxy
    exact hIB' y hy x hx ((hsymm x y).mp hxy)
  have hdom (x : V) :
      restrictWeights I w x + restrictWeights A w x + restrictWeights B w x ≤ w x := by
    by_cases hi : x ∈ I
    · have ha : x ∉ A := fun ha => Finset.disjoint_left.mp hIA hi ha
      have hb : x ∉ B := fun hb => Finset.disjoint_left.mp hIB hi hb
      simp only [restrictWeights, if_pos hi, if_neg ha, if_neg hb, add_zero, le_refl]
    · by_cases ha : x ∈ A
      · have hb : x ∉ B := fun hb => Finset.disjoint_left.mp hAB ha hb
        simp only [restrictWeights, if_neg hi, if_pos ha, if_neg hb, zero_add, add_zero, le_refl]
      · by_cases hb : x ∈ B
        · simp only [restrictWeights, if_neg hi, if_neg ha, if_pos hb, zero_add, le_refl]
        · simpa only [restrictWeights, if_neg hi, if_neg ha, if_neg hb, zero_add] using hw x
  have hzero (x y : V) (hxy : R x y) :=
    And.intro (restrictWeights_mul_zero R I I hII' w x y hxy)
      (And.intro (restrictWeights_mul_zero R I A hIA' w x y hxy)
      (And.intro (restrictWeights_mul_zero R I B hIB' w x y hxy)
      (And.intro (restrictWeights_mul_zero R A I hAI' w x y hxy)
      (And.intro (restrictWeights_mul_zero R B I hBI' w x y hxy)
      (And.intro (restrictWeights_mul_zero R A A hA w x y hxy)
        (restrictWeights_mul_zero R B B hB w x y hxy))))))
  have hs := scaled_crown_functions R w (restrictWeights I w) (restrictWeights A w)
    (restrictWeights B w) (restrictWeights_nonneg I w hw) (restrictWeights_nonneg A w hw)
    (restrictWeights_nonneg B w hw) hdom hzero
    (by simpa only [restrictWeights_sum] using hcore)
    (by simpa only [restrictWeights_sum] using hcover)
  simpa only [restrictWeights_sum] using hs
theorem scaled_crown_sparse_half
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (I A B : Finset V)
    (hIA : Disjoint I A) (hIB : Disjoint I B) (hAB : Disjoint A B)
    (hI : ∀ x ∈ I, ∀ y ∈ I ∪ A ∪ B, ¬ R x y)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ R x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ R x y)
    (hcore : (∑ x ∈ I, w x) ≤ 1 / 2)
    (hcover : 1 / 2 ≤ (∑ x ∈ I, w x) + (∑ x ∈ A, w x) + (∑ x ∈ B, w x))
    (hcost : (1 / 2 - ∑ x ∈ I, w x) ^ 2 / 2 ≤ 1 / 25) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 1 := by
  obtain ⟨s, hs0, hsm, hsQ, _⟩ :=
    scaled_crown R hsymm w hw I A B hIA hIB hAB hI hA hB hcore hcover
  refine ⟨s, hs0, hsm, ?_⟩
  linarith
end W113Vega13
namespace W113Vega13
open scoped BigOperators
structure Admissible (w : Vertex → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ w z
  mass : (∑ z, w z) = 1
  p4_pos : 0 < w (p 4)
  sym10 : w (t 1) ≤ w (t 0)
  sym30 : w (t 3) ≤ w (t 0)
  sym43 : w (t 4) ≤ w (t 3)
  pentagon : (∑ i : Fin 5, w (p i)) ≤ 1 / 2
  dense : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0)
  independent : ∀ I : Finset Vertex,
    (∀ x ∈ I, ∀ y ∈ I, ¬ Adj x y) → (∑ z ∈ I, w z) < 2 / 5
def SparseHalf (w : Vertex → ℝ) : Prop :=
  ∃ s : Vertex → ℝ,
    (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
    25 * (∑ x, ∑ y, if Adj x y then s x * s y else 0) ≤ 1
theorem quadratic_eq_classical (w : Vertex → ℝ) :
    (∑ x, ∑ y, if Adj x y then w x * w y else 0) =
      ∑ x, ∑ y, @ite ℝ (Adj x y) (Classical.propDecidable (Adj x y))
        (w x * w y) 0 := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : Adj x y
  · simp only [if_pos hxy]
  · simp only [if_neg hxy]
def FullSetCertificate (w : Vertex → ℝ) : Prop :=
  ∃ (F : Finset Vertex) (v : Vertex), v ∉ F ∧
    0 ≤ (∑ z, w z) - 2 * (∑ x ∈ F, w x) ∧
    0 ≤ 2 * ((∑ x ∈ F, w x) + w v) - (∑ z, w z) ∧
    0 ≤ (∑ z, w z) ^ 2 -
      25 * ((∑ x ∈ F, ∑ y ∈ F, if Adj x y then w x * w y else 0) +
        2 * ((∑ z, w z) / 2 - ∑ x ∈ F, w x) *
          (∑ x ∈ F, if Adj x v then w x else 0))
theorem sparse_half_of_certificate (w : Vertex → ℝ) (ha : Admissible w)
    (hc : FullSetCertificate w) : SparseHalf w := by
  obtain ⟨F, v, hvF, hA, hB, hP⟩ := hc
  exact sparse_half_of_homogeneous_certificate Adj adj_symm adj_irrefl
    w ha.nonneg ha.mass F v hvF hA hB hP
theorem h1_of_sparse_half
    (solve : ∀ w : Vertex → ℝ, Admissible w → SparseHalf w) :
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H1 := by
  intro w hw0 hsum hp4 h10 h30 h43 hP hQ hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hQ
  obtain ⟨s, hs0, hsum', hcost⟩ :=
    solve w ⟨hw0, hsum, hp4, h10, h30, h43, hP, hQ', hI⟩
  refine ⟨s, hs0, hsum', ?_⟩
  rw [quadratic_eq_classical] at hcost
  exact hcost
end W113Vega13

namespace W113Vega13.FlatTransport
open scoped BigOperators
open W113Vega13.AffineSelectors
theorem energy_transport {V U : Type*} [Fintype V] [Fintype U]
    (e : V ≃ U) (R : V → V → Prop) [DecidableRel R]
    (S : U → U → Prop) [DecidableRel S] (h : ∀ v u, R v u ↔ S (e v) (e u))
    (t : U → ℝ) : energy R (fun v => t (e v)) = energy S t := by
  let f (i j : U) : ℝ := if S i j then t i * t j else 0
  calc
    _ = ∑ v : V, ∑ u : V, f (e v) (e u) := by
      unfold energy
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      simp only [f, h v u]
    _ = ∑ v : V, ∑ j : U, f (e v) j :=
      Finset.sum_congr rfl fun v _ => e.sum_comp (f (e v))
    _ = _ := e.sum_comp (fun i : U => ∑ j : U, f i j)
theorem sparse_half_transport {V U : Type*} [Fintype V] [Fintype U]
    (e : V ≃ U) (R : V → V → Prop) [DecidableRel R]
    (S : U → U → Prop) [DecidableRel S] (h : ∀ v u, R v u ↔ S (e v) (e u))
    (w : V → ℝ)
    (hs : ∃ t : U → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ w (e.symm i)) ∧
      (∑ i, t i) = 1/2 ∧ 25 * energy S t ≤ 1) :
    ∃ s : V → ℝ, (∀ v, 0 ≤ s v ∧ s v ≤ w v) ∧
      (∑ v, s v) = 1/2 ∧ 25 * energy R s ≤ 1 := by
  obtain ⟨t, ht, htMass, htCost⟩ := hs
  exact ⟨fun v => t (e v), fun v => by simpa only [e.symm_apply_apply] using ht (e v),
    (e.sum_comp t).trans htMass, by rwa [energy_transport e R S h t]⟩
end W113Vega13.FlatTransport

namespace W113Vega13.FlatVega
open scoped BigOperators
open AffineSelectors
def masks : Fin 13 → ℕ := ![300, 312, 593, 579, 1158, 3139, 4268, 2384, 4739, 3340, 4656, 4768, 3392]
def graph (i j : Fin 13) : Prop := (masks i).testBit j.val = true
instance : DecidableRel graph := fun _ _ => inferInstanceAs (Decidable (_ = true))
abbrev flatten : Vertex ≃ Fin 13 := finSumFinEquiv
def weights (w : Vertex → ℝ) (i : Fin 13) : ℝ := w (flatten.symm i)
set_option maxRecDepth 100000 in
theorem graph_agrees (v u : Vertex) : Adj v u ↔ graph (flatten v) (flatten u) := by
  revert v u
  decide +kernel
theorem weights_mass (w : Vertex → ℝ) (h : Admissible w) : (∑ i, weights w i) = 1 :=
  (flatten.symm.sum_comp w).trans h.mass
theorem sparse_half_of_flat (w : Vertex → ℝ)
    (hs : ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ weights w i) ∧
      (∑ i, s i) = 1/2 ∧ 25 * energy graph s ≤ 1) : SparseHalf w :=
  FlatTransport.sparse_half_transport flatten Adj graph graph_agrees w hs
end W113Vega13.FlatVega

namespace W113Vega13
open scoped BigOperators
theorem exists_positive_weight_nonneg
    {ι : Type*} [Fintype ι] (a r : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hsum : (∑ i, a i) = 1)
    (hmix : 0 ≤ ∑ i, a i * r i) :
    ∃ i, 0 < a i ∧ 0 ≤ r i := by
  classical
  by_contra h
  have hr (i : ι) (hi : 0 < a i) : r i < 0 :=
    lt_of_not_ge fun hi' => h ⟨i, hi, hi'⟩
  have hterm (i : ι) : a i * r i ≤ 0 := by
    by_cases hi : a i = 0
    · simp only [hi, zero_mul, le_refl]
    · have hi' : 0 < a i := lt_of_le_of_ne (ha i) (Ne.symm hi)
      exact le_of_lt (mul_neg_of_pos_of_neg hi' (hr i hi'))
  have hex : ∃ i, 0 < a i := by
    by_contra hpos
    have hi (i : ι) : a i ≤ 0 := le_of_not_gt fun hi' => hpos ⟨i, hi'⟩
    have hz : (∑ i, a i) ≤ 0 := Finset.sum_nonpos fun i _ => hi i
    rw [hsum] at hz
    linarith
  obtain ⟨i, hi⟩ := hex
  have hneg : (∑ j, a j * r j) < ∑ _j : ι, (0 : ℝ) := by
    apply Finset.sum_lt_sum
    · intro j _
      exact hterm j
    · exact ⟨i, Finset.mem_univ i, mul_neg_of_pos_of_neg hi (hr i hi)⟩
  have hneg' : (∑ j, a j * r j) < 0 := by simpa only [Finset.sum_const_zero] using hneg
  exact (not_lt_of_ge hmix) hneg'
noncomputable def endpointMargin (w : Vertex → ℝ) (F : Finset Vertex) (v : Vertex) : ℝ :=
  (∑ z, w z) ^ 2 -
    25 * ((∑ x ∈ F, ∑ y ∈ F, if Adj x y then w x * w y else 0) +
      2 * ((∑ z, w z) / 2 - ∑ x ∈ F, w x) *
        (∑ x ∈ F, if Adj x v then w x else 0))
theorem sparse_half_of_endpoint_mixture
    {ι : Type*} [Fintype ι]
    (w : Vertex → ℝ) (hw : Admissible w)
    (F : ι → Finset Vertex) (v : ι → Vertex) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hasum : (∑ i, a i) = 1)
    (hvF : ∀ i, v i ∉ F i)
    (hA : ∀ i, 0 ≤ (∑ z, w z) - 2 * (∑ x ∈ F i, w x))
    (hB : ∀ i, 0 ≤ 2 * ((∑ x ∈ F i, w x) + w (v i)) - (∑ z, w z))
    (hmix : 0 ≤ ∑ i, a i * endpointMargin w (F i) (v i)) : SparseHalf w := by
  obtain ⟨i, _, hi⟩ :=
    exists_positive_weight_nonneg a (fun i => endpointMargin w (F i) (v i)) ha hasum hmix
  exact sparse_half_of_certificate w hw ⟨F i, v i, hvF i, hA i, hB i, hi⟩
end W113Vega13

namespace W113Vega13.GraphMatrixBridge
open W113Vega13
open W113Vega13.QuadraticCertificate
open scoped BigOperators
abbrev indexEquiv : Vertex ≃ Fin 13 := finSumFinEquiv
def coordinates (w : Vertex → ℝ) : Fin 13 → ℝ := fun i => w (indexEquiv.symm i)
def ones : Linear 13 := fun _ => 1
def indicator (F : Finset Vertex) : Linear 13 :=
  fun i => if indexEquiv.symm i ∈ F then 1 else 0
def gap (F : Finset Vertex) : Linear 13 := fun i => 1 - 2 * indicator F i
def neighbors (F : Finset Vertex) (v : Vertex) : Linear 13 :=
  fun i => if indexEquiv.symm i ∈ F ∧ Adj (indexEquiv.symm i) v then 1 else 0
def edges (F : Finset Vertex) : Quadratic 13 :=
  fun i j => if indexEquiv.symm i ∈ F ∧ indexEquiv.symm j ∈ F ∧
    Adj (indexEquiv.symm i) (indexEquiv.symm j) then 1 else 0
def endpoint (F : Finset Vertex) (v : Vertex) : Quadratic 13 :=
  sub (outer ones ones) (scale 25 (add (edges F) (outer (gap F) (neighbors F v))))
theorem eval_reindex (f : Vertex → ℝ) :
    (∑ i : Fin 13, f (indexEquiv.symm i)) = ∑ x, f x :=
  indexEquiv.symm.sum_comp f
theorem eval_ones (w : Vertex → ℝ) :
    evalLinear ones (coordinates w) = ∑ x, w x := by
  simpa only [evalLinear, ones, Int.cast_one, one_mul, coordinates] using eval_reindex w
theorem eval_indicator (w : Vertex → ℝ) (F : Finset Vertex) :
    evalLinear (indicator F) (coordinates w) = ∑ x ∈ F, w x := by
  calc
    _ = ∑ i : Fin 13, if indexEquiv.symm i ∈ F then w (indexEquiv.symm i) else 0 := by
      unfold evalLinear indicator coordinates
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    _ = ∑ x : Vertex, if x ∈ F then w x else 0 := eval_reindex (fun x : Vertex => if x ∈ F then w x else 0)
    _ = _ := by simp
theorem eval_gap (w : Vertex → ℝ) (F : Finset Vertex) :
    evalLinear (gap F) (coordinates w) = (∑ x, w x) - 2 * (∑ x ∈ F, w x) := by
  rw [← eval_ones, ← eval_indicator]
  simp only [evalLinear, gap, ones, Int.cast_sub, Int.cast_mul, Int.cast_one,
    Int.cast_ofNat, sub_mul, one_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem eval_neighbors (w : Vertex → ℝ) (F : Finset Vertex) (v : Vertex) :
    evalLinear (neighbors F v) (coordinates w) =
    ∑ x ∈ F, if Adj x v then w x else 0 := by
  calc
    _ = ∑ i : Fin 13, if indexEquiv.symm i ∈ F then
          (if Adj (indexEquiv.symm i) v then w (indexEquiv.symm i) else 0) else 0 := by
      unfold evalLinear neighbors coordinates
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hF : indexEquiv.symm i ∈ F <;> by_cases hA : Adj (indexEquiv.symm i) v <;>
        simp [hF, hA]
    _ = ∑ x : Vertex, if x ∈ F then (if Adj x v then w x else 0) else 0 :=
      eval_reindex (fun x : Vertex => if x ∈ F then (if Adj x v then w x else 0) else 0)
    _ = _ := by simp
theorem eval_edges (w : Vertex → ℝ) (F : Finset Vertex) :
    eval (edges F) (coordinates w) =
      ∑ x ∈ F, ∑ y ∈ F, if Adj x y then w x * w y else 0 := by
  let f : Vertex → Vertex → ℝ := fun x y =>
    if x ∈ F then (if y ∈ F then (if Adj x y then w x * w y else 0) else 0) else 0
  calc
    _ = ∑ i : Fin 13, ∑ j : Fin 13, f (indexEquiv.symm i) (indexEquiv.symm j) := by
      unfold eval edges coordinates
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : indexEquiv.symm i ∈ F <;> by_cases hj : indexEquiv.symm j ∈ F <;>
        by_cases ha : Adj (indexEquiv.symm i) (indexEquiv.symm j) <;> simp [f, hi, hj, ha]
    _ = ∑ i : Fin 13, ∑ y : Vertex, f (indexEquiv.symm i) y :=
      Finset.sum_congr rfl fun i _ => eval_reindex (f (indexEquiv.symm i))
    _ = ∑ x : Vertex, ∑ y : Vertex, f x y := eval_reindex (fun x : Vertex => ∑ y : Vertex, f x y)
    _ = _ := by
      calc
        _ = ∑ x : Vertex, if x ∈ F then
              (∑ y ∈ F, if Adj x y then w x * w y else 0) else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ F <;> simp [f, hx]
        _ = _ := by simp
theorem eval_endpoint (w : Vertex → ℝ) (F : Finset Vertex) (v : Vertex) :
    eval (endpoint F v) (coordinates w) = endpointMargin w F v := by
  rw [endpoint, eval_sub, eval_outer, eval_scale, eval_add, eval_edges, eval_outer,
    eval_ones, eval_gap, eval_neighbors]
  unfold endpointMargin
  push_cast
  ring
end W113Vega13.GraphMatrixBridge

namespace W113Vega13.CanonicalForms
open scoped BigOperators
open QuadraticCertificate
def subtract (a b : Linear 13) : Linear 13 := fun i => a i - b i
def times (d : ℤ) (a : Linear 13) : Linear 13 := fun i => d * a i
theorem eval_subtract (a b : Linear 13) (x : Fin 13 → ℝ) :
    evalLinear (subtract a b) x = evalLinear a x - evalLinear b x := by
  simp only [evalLinear, subtract, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
theorem eval_times (d : ℤ) (a : Linear 13) (x : Fin 13 → ℝ) :
    evalLinear (times d a) x = (d : ℝ) * evalLinear a x := by
  simp only [evalLinear, times, Int.cast_mul, mul_assoc, Finset.mul_sum]
def massAt (u : Vertex) : Linear 13 := GraphMatrixBridge.indicator {u}
theorem eval_massAt (w : Vertex → ℝ) (u : Vertex) :
    evalLinear (massAt u) (GraphMatrixBridge.coordinates w) = w u := by
  simpa only [massAt, Finset.sum_singleton] using GraphMatrixBridge.eval_indicator w {u}
def pentagon : Finset Vertex := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
theorem pentagon_sum (w : Vertex → ℝ) :
    (∑ z ∈ pentagon, w z) = ∑ i : Fin 5, w (p i) := by
  simp only [pentagon, Finset.sum_map, Function.Embedding.coeFn_mk, p]
def coordinate (i : Fin 13) : Constraint 13 :=
  ⟨massAt (GraphMatrixBridge.indexEquiv.symm i), decide (i = 4)⟩
def independence (k : Fin 21) : Constraint 13 :=
  ⟨subtract (times 2 GraphMatrixBridge.ones) (times 5 (GraphMatrixBridge.indicator (independentSet k))), true⟩
def symmetry (a b : Fin 8) : Constraint 13 := ⟨subtract (massAt (t a)) (massAt (t b)), false⟩
def pentagonLight : Constraint 13 :=
  ⟨subtract GraphMatrixBridge.ones (times 2 (GraphMatrixBridge.indicator pentagon)), false⟩
def semantic (k : Fin 38) : Constraint 13 :=
  if h : k.val < 13 then coordinate ⟨k.val, h⟩
  else if h' : k.val < 34 then independence ⟨k.val - 13, by omega⟩
  else match k.val with
    | 34 => symmetry 0 1
    | 35 => symmetry 0 3
    | 36 => symmetry 3 4
    | _ => pentagonLight
theorem coordinate_holds (w : Vertex → ℝ) (hw : Admissible w) (i : Fin 13) :
    Holds (coordinate i) (GraphMatrixBridge.coordinates w) := by
  by_cases hi : i = 4
  · subst i
    have hv : GraphMatrixBridge.indexEquiv.symm (4 : Fin 13) = p 4 := by decide
    simpa only [Holds, coordinate, decide_true, if_true, eval_massAt, hv] using hw.p4_pos
  · simpa only [Holds, coordinate, decide_eq_false hi, Bool.false_eq_true, if_false,
      eval_massAt] using hw.nonneg (GraphMatrixBridge.indexEquiv.symm i)
theorem independence_holds (w : Vertex → ℝ) (hw : Admissible w) (k : Fin 21) :
    Holds (independence k) (GraphMatrixBridge.coordinates w) := by
  simpa only [Holds, independence, if_true, eval_subtract, eval_times, Int.cast_ofNat,
    GraphMatrixBridge.eval_ones, GraphMatrixBridge.eval_indicator] using
    independent_form_pos w hw.mass hw.independent k
theorem symmetry_holds (w : Vertex → ℝ) (a b : Fin 8) (hab : w (t b) ≤ w (t a)) :
    Holds (symmetry a b) (GraphMatrixBridge.coordinates w) := by
  simpa only [Holds, symmetry, Bool.false_eq_true, if_false, eval_subtract, eval_massAt] using
    (sub_nonneg.mpr hab)
theorem pentagonLight_holds (w : Vertex → ℝ) (hw : Admissible w) :
    Holds pentagonLight (GraphMatrixBridge.coordinates w) := by
  simpa only [Holds, pentagonLight, Bool.false_eq_true, if_false, eval_subtract, eval_times, Int.cast_ofNat,
    GraphMatrixBridge.eval_indicator, GraphMatrixBridge.eval_ones, pentagon_sum] using
    pentagon_light_nonneg w hw.mass hw.pentagon
theorem semantic_holds (w : Vertex → ℝ) (hw : Admissible w) (k : Fin 38) :
    Holds (semantic k) (GraphMatrixBridge.coordinates w) := by
  unfold semantic
  split_ifs with h h'
  · exact coordinate_holds w hw _
  · exact independence_holds w hw _
  · have ht : k.val = 34 ∨ k.val = 35 ∨ k.val = 36 ∨ k.val = 37 := by omega
    rcases ht with ha | hb | hc | hd
    · simpa only [ha] using symmetry_holds w 0 1 hw.sym10
    · simpa only [hb] using symmetry_holds w 0 3 hw.sym30
    · simpa only [hc] using symmetry_holds w 3 4 hw.sym43
    · simpa only [hd] using pentagonLight_holds w hw
def literalForms : Fin 38 → Linear 13 :=
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![2, 2, -3, -3, 2, -3, 2, 2, -3, 2, 2, 2, 2],
    ![2, 2, 2, -3, -3, -3, 2, 2, -3, 2, 2, 2, 2],
    ![-3, -3, 2, 2, 2, 2, -3, 2, 2, -3, 2, 2, 2],
    ![-3, 2, 2, 2, -3, 2, -3, 2, 2, -3, 2, 2, 2],
    ![-3, -3, 2, 2, 2, 2, 2, -3, 2, 2, -3, 2, 2],
    ![2, -3, -3, 2, 2, 2, 2, -3, 2, 2, -3, 2, 2],
    ![2, 2, -3, -3, 2, 2, 2, -3, 2, 2, -3, 2, 2],
    ![-3, 2, 2, 2, -3, 2, -3, 2, 2, 2, 2, -3, 2],
    ![2, 2, 2, -3, -3, 2, 2, 2, -3, 2, 2, -3, 2],
    ![2, 2, 2, 2, -3, 2, -3, 2, -3, 2, 2, -3, 2],
    ![2, -3, -3, 2, 2, 2, 2, 2, 2, 2, -3, -3, 2],
    ![-3, -3, 2, 2, 2, 2, -3, 2, 2, 2, -3, -3, 2],
    ![2, 2, -3, -3, 2, 2, 2, 2, -3, 2, -3, -3, 2],
    ![2, 2, 2, 2, 2, 2, -3, 2, -3, 2, -3, -3, 2],
    ![2, 2, 2, -3, -3, -3, 2, 2, 2, 2, 2, 2, -3],
    ![2, -3, -3, 2, 2, 2, 2, -3, 2, 2, 2, 2, -3],
    ![2, 2, -3, -3, 2, -3, 2, -3, 2, 2, 2, 2, -3],
    ![-3, 2, 2, 2, -3, 2, 2, 2, 2, -3, 2, 2, -3],
    ![2, 2, 2, 2, -3, -3, 2, 2, 2, -3, 2, 2, -3],
    ![-3, -3, 2, 2, 2, 2, 2, -3, 2, -3, 2, 2, -3],
    ![2, 2, 2, 2, 2, -3, 2, -3, 2, -3, 2, 2, -3],
    ![0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0],
    ![-1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1]]
def strictFlag (k : Fin 38) : Bool := decide (k = 4 ∨ (13 ≤ k.val ∧ k.val < 34))
def raw (k : Fin 38) : Constraint 13 := ⟨literalForms k, strictFlag k⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem literal_coefficients (k : Fin 38) (i : Fin 13) :
    (raw k).form i = (semantic k).form i := by
  revert k i
  decide +kernel
theorem literal_strictness (k : Fin 38) : (raw k).strict = (semantic k).strict := by
  revert k
  decide +kernel
theorem raw_holds (w : Vertex → ℝ) (hw : Admissible w) (k : Fin 38) :
    Holds (raw k) (GraphMatrixBridge.coordinates w) := by
  unfold Holds
  rw [literal_strictness, show (raw k).form = (semantic k).form from funext (literal_coefficients k)]
  exact semantic_holds w hw k
def baseContext : Context 13 := (List.finRange 38).map raw
theorem base_valid (w : Vertex → ℝ) (hw : Admissible w) :
    Valid baseContext (GraphMatrixBridge.coordinates w) := by
  intro c hc
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
  exact raw_holds w hw k
end W113Vega13.CanonicalForms

namespace W113Vega13
open scoped BigOperators
def crownI (k : Fin 5) : Finset Vertex :=
  match k.val with
  | 0 => {p 0, p 1}
  | 1 => {p 1, p 2}
  | 2 => {p 2, p 3}
  | 3 => {p 3, p 4}
  | _ => {p 4, p 0}
def crownA (k : Fin 5) : Finset Vertex :=
  match k.val with
  | 0 => {t 2, t 4, t 7}
  | 1 => {t 2, t 7}
  | 2 => {t 0, t 2, t 7}
  | 3 => {t 0, t 7}
  | _ => {t 4, t 7}
def crownB (k : Fin 5) : Finset Vertex :=
  match k.val with
  | 0 => {t 1, t 5, t 6}
  | 1 => {t 5, t 6}
  | 2 => {t 3, t 5, t 6}
  | 3 => {t 3, t 6}
  | _ => {t 1, t 6}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem crown_properties (k : Fin 5) :
    Disjoint (crownI k) (crownA k) ∧
    Disjoint (crownI k) (crownB k) ∧
    Disjoint (crownA k) (crownB k) ∧
    (∀ x ∈ crownI k, ∀ y ∈ crownI k ∪ crownA k ∪ crownB k, ¬ Adj x y) ∧
    (∀ x ∈ crownA k, ∀ y ∈ crownA k, ¬ Adj x y) ∧
    (∀ x ∈ crownB k, ∀ y ∈ crownB k, ¬ Adj x y) := by
  have sep : ∀ (j : Fin 5) (x : Vertex),
      ¬ (x ∈ crownI j ∧ x ∈ crownA j) ∧
      ¬ (x ∈ crownI j ∧ x ∈ crownB j) ∧
      ¬ (x ∈ crownA j ∧ x ∈ crownB j) := by decide +kernel
  have edge : ∀ (j : Fin 5) (x y : Vertex),
      ¬ (x ∈ crownI j ∧ y ∈ crownI j ∪ crownA j ∪ crownB j ∧ Adj x y) ∧
      ¬ (x ∈ crownA j ∧ y ∈ crownA j ∧ Adj x y) ∧
      ¬ (x ∈ crownB j ∧ y ∈ crownB j ∧ Adj x y) := by decide +kernel
  refine ⟨Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_,
    Finset.disjoint_left.mpr ?_, ?_, ?_, ?_⟩
  · intro x hx hy
    exact (sep k x).1 ⟨hx, hy⟩
  · intro x hx hy
    exact (sep k x).2.1 ⟨hx, hy⟩
  · intro x hx hy
    exact (sep k x).2.2 ⟨hx, hy⟩
  · intro x hx y hy ha
    exact (edge k x y).1 ⟨hx, hy, ha⟩
  · intro x hx y hy ha
    exact (edge k x y).2.1 ⟨hx, hy, ha⟩
  · intro x hx y hy ha
    exact (edge k x y).2.2 ⟨hx, hy, ha⟩
theorem crown_core_mass_lt (k : Fin 5) (w : Vertex → ℝ) (ha : Admissible w) :
    (∑ x ∈ crownI k, w x) < 2 / 5 := by
  apply ha.independent
  intro x hx y hy
  exact (crown_properties k).2.2.2.1 x hx y
    (by simp only [Finset.mem_union]; exact Or.inl (Or.inl hy))
theorem sparse_half_from_crown_mass (k : Fin 5) (w : Vertex → ℝ) (ha : Admissible w)
    (hcover : 1 / 2 ≤ (∑ x ∈ crownI k, w x) +
      (∑ x ∈ crownA k, w x) + (∑ x ∈ crownB k, w x))
    (hlarge : 109 / 500 ≤ ∑ x ∈ crownI k, w x) : SparseHalf w := by
  obtain ⟨hIA, hIB, hAB, hI, hA, hB⟩ := crown_properties k
  have hcore : (∑ x ∈ crownI k, w x) ≤ 1 / 2 := by
    have hi := crown_core_mass_lt k w ha
    linarith
  apply scaled_crown_sparse_half Adj adj_symm w ha.nonneg (crownI k) (crownA k)
    (crownB k) hIA hIB hAB hI hA hB hcore hcover
  nlinarith [mul_nonneg (show 0 ≤ (∑ x ∈ crownI k, w x) - 109 / 500 by linarith)
    (show 0 ≤ 1 / 2 - ∑ x ∈ crownI k, w x by linarith)]
end W113Vega13

namespace W113Vega13.ThresholdPartition
def Cell {I : Type*} (L T : ℝ) (u v : I → ℝ) (b : I → Bool) : Prop :=
  ∀ i, if b i then L ≤ u i ∧ v i ≤ T else u i ≤ L
theorem cover {I : Type*} (L T : ℝ) (u v : I → ℝ) (P : Prop)
    (positive : ∀ i, L ≤ u i → T ≤ v i → P)
    (residual : ∀ b : I → Bool, Cell L T u v b → P) : P := by
  classical
  by_cases h : ∃ i, L ≤ u i ∧ T ≤ v i
  · obtain ⟨i, hi, hj⟩ := h
    exact positive i hi hj
  · let b : I → Bool := fun i => decide (L ≤ u i)
    apply residual b
    intro i
    by_cases hi : L ≤ u i
    · simp only [b, decide_eq_true hi, if_true]
      exact ⟨hi, le_of_lt (lt_of_not_ge (fun hj => h ⟨i, hi, hj⟩))⟩
    · simp only [b, decide_eq_false hi, Bool.false_eq_true, if_false]
      exact le_of_lt (lt_of_not_ge hi)
theorem forget {I : Type*} {L T : ℝ} {u v : I → ℝ} {b : I → Bool}
    (h : Cell L T u v b) (i : I) : if b i then v i ≤ T else u i ≤ L := by
  have hi := h i
  cases hb : b i <;> simp only [hb, Bool.false_eq_true, if_false, if_true] at hi ⊢
  · exact hi
  · exact hi.2
end W113Vega13.ThresholdPartition

namespace W113Vega13
open scoped BigOperators
def cellTemplate (i : Fin 5) : Fin 5 :=
  match i.val with
  | 0 => 0
  | 1 => 4
  | 2 => 1
  | 3 => 2
  | _ => 3
noncomputable def pairMass (w : Vertex → ℝ) (i : Fin 5) : ℝ :=
  ∑ x ∈ crownI (cellTemplate i), w x
noncomputable def availableMass (w : Vertex → ℝ) (i : Fin 5) : ℝ :=
  pairMass w i + (∑ x ∈ crownA (cellTemplate i), w x) +
    (∑ x ∈ crownB (cellTemplate i), w x)
def InComplementCell (bits : Fin 5 → Bool) (w : Vertex → ℝ) : Prop :=
  ∀ i, if bits i then availableMass w i ≤ 1 / 2 else pairMass w i ≤ 11 / 50
theorem h1_of_all_complement_cells
    (solve : ∀ (bits : Fin 5 → Bool) (w : Vertex → ℝ),
      Admissible w → InComplementCell bits w → SparseHalf w) :
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H1 := by
  apply h1_of_sparse_half
  intro w hw
  classical
  by_cases hg : ∃ i : Fin 5, 11 / 50 ≤ pairMass w i ∧ 1 / 2 ≤ availableMass w i
  · obtain ⟨i, hl, hc⟩ := hg
    apply sparse_half_from_crown_mass (cellTemplate i) w hw hc
    change 109 / 500 ≤ pairMass w i
    linarith only [hl]
  · let bits : Fin 5 → Bool := fun i => decide (11 / 50 ≤ pairMass w i)
    apply solve bits w hw
    intro i
    by_cases hl : 11 / 50 ≤ pairMass w i
    · simp only [bits, decide_eq_true hl, if_true]
      exact le_of_lt (lt_of_not_ge fun hc => hg ⟨i, hl, hc⟩)
    · simp only [bits, decide_eq_false hl, Bool.false_eq_true, if_false]
      exact le_of_lt (lt_of_not_ge hl)
end W113Vega13
namespace W113Vega13
abbrev InStrongCell (bs : Fin 5 → Bool) (w : Vertex → ℝ) :=
  ThresholdPartition.Cell (11/50) (1/2) (pairMass w) (availableMass w) bs
theorem strongCell_broad {bs : Fin 5 → Bool} {w : Vertex → ℝ}
    (h : InStrongCell bs w) : InComplementCell bs w := ThresholdPartition.forget h
theorem h1_of_all_strong_cells
    (solve : ∀ (bs : Fin 5 → Bool) (w : Vertex → ℝ),
      Admissible w → InStrongCell bs w → SparseHalf w) :
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H1 := by
  apply h1_of_sparse_half
  intro w hw
  apply ThresholdPartition.cover (11/50) (1/2) (pairMass w) (availableMass w) (SparseHalf w)
  · intro i hl hc
    apply sparse_half_from_crown_mass (cellTemplate i) w hw hc
    change 109/500 ≤ pairMass w i
    linarith only [hl]
  · exact fun bs h => solve bs w hw h
end W113Vega13
namespace W113Vega13.OuterForms
open scoped BigOperators
open QuadraticCertificate GraphMatrixBridge
def plus (L M : Linear 13) : Linear 13 := fun z => L z + M z
def scaledDiff (a b : ℤ) (L M : Linear 13) : Linear 13 := fun z => a * L z - b * M z
theorem eval_plus (L M : Linear 13) (x : Fin 13 → ℝ) :
    evalLinear (plus L M) x = evalLinear L x + evalLinear M x := by
  simp only [evalLinear, plus, Int.cast_add, add_mul, Finset.sum_add_distrib]
theorem eval_scaledDiff (a b : ℤ) (L M : Linear 13) (x : Fin 13 → ℝ) :
    evalLinear (scaledDiff a b L M) x = (a : ℝ) * evalLinear L x - (b : ℝ) * evalLinear M x := by
  simp only [evalLinear, scaledDiff, Int.cast_sub, Int.cast_mul, sub_mul,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
def pair (i : Fin 5) := indicator (crownI (cellTemplate i))
def available (i : Fin 5) :=
  plus (plus (pair i) (indicator (crownA (cellTemplate i)))) (indicator (crownB (cellTemplate i)))
theorem pair_value (i : Fin 5) (w : Vertex → ℝ) :
    evalLinear (pair i) (coordinates w) = pairMass w i := eval_indicator w _
theorem available_value (i : Fin 5) (w : Vertex → ℝ) :
    evalLinear (available i) (coordinates w) = availableMass w i := by
  simp only [available, eval_plus, pair_value, eval_indicator, availableMass]
def bits (cell : ℕ) (i : Fin 5) : Bool := cell.testBit (4 - i.val)
def region (b : Bool) (i : Fin 5) : Linear 13 :=
  if b then scaledDiff 1 2 ones (available i) else scaledDiff 11 50 ones (pair i)
theorem region_value_nonneg (w : Vertex → ℝ) (hw : Admissible w) (sel : Fin 5 → Bool)
    (hh : InComplementCell sel w) (i : Fin 5) :
    0 ≤ evalLinear (region (sel i) i) (coordinates w) := by
  have hi := hh i
  cases hb : sel i with
  | false =>
    simp only [hb, Bool.false_eq_true, if_false] at hi
    simp only [region, Bool.false_eq_true, if_false, eval_scaledDiff, eval_ones, hw.mass,
      pair_value, Int.cast_ofNat, mul_one]
    linarith only [hi]
  | true =>
    simp only [hb, if_true] at hi
    simp only [region, if_true, eval_scaledDiff, eval_ones, hw.mass, available_value,
      Int.cast_one, Int.cast_ofNat, mul_one]
    linarith only [hi]
end W113Vega13.OuterForms
namespace W113Vega13.OuterForms
open GraphMatrixBridge QuadraticCertificate
def lowerThreshold (i : Fin 5) := scaledDiff 50 11 (pair i) ones
theorem threshold_value (w : Vertex → ℝ) (hw : Admissible w) (sel : Fin 5 → Bool)
    (hh : InStrongCell sel w) (i : Fin 5) (hi : sel i = true) :
    0 ≤ evalLinear (lowerThreshold i) (coordinates w) := by
  have hu := hh i
  simp only [hi, if_true] at hu
  simp only [lowerThreshold, eval_scaledDiff, pair_value, eval_ones, hw.mass,
    Int.cast_ofNat, mul_one]
  linarith only [hu.1]
end W113Vega13.OuterForms

namespace W113Vega13.AffineWireTree
open scoped BigOperators
open QuadraticCertificate AffineClosure
abbrev Bytes := List ℕ
abbrev Handler := Context 13 → Bytes → Option Bytes
def Solves {n : ℕ} (ctx : Context n) (goal : (Fin n → ℝ) → Prop) : Prop :=
  ∀ x, (∀ i, 0 ≤ x i) → (∑ i, x i) = 1 → Valid ctx x → goal x
theorem combine {n : ℕ} (ctx : Context n) (l : Linear n) (goal : (Fin n → ℝ) → Prop)
    (yes : Solves (positive ctx l) goal) (no : Solves (negative ctx l) goal) : Solves ctx goal := by
  intro x hx hs hc
  rcases wireSplit ctx l x hc with hy | hn
  · exact yes x hx hs hy
  · exact no x hx hs hn
inductive Head (ctx : Context 13) where
  | split (l : Linear 13)
  | leaf
  | closed (kind : Kind) (c : AffineCapacity.Implication (withTotal ctx).length)
def readHead (ctx : Context 13) : AffineCodec.Reader (Head ctx) := do
  match ← AffineCodec.readU with
  | 0 => return .split (← AffineCodec.readVector)
  | 1 => return .leaf
  | 2 =>
      let (kind, c) ← readClosure ctx
      return .closed kind c
  | _ => AffineCodec.reject
def walk (leaf : Handler) : ℕ → Context 13 → Bytes → Option Bytes
  | 0, _, _ => none
  | depth + 1, ctx, bytes =>
      match readHead ctx bytes with
      | none => none
      | some (.leaf, rest) => leaf ctx rest
      | some (.closed kind c, rest) => if AffineClosure.check ctx kind c then some rest else none
      | some (.split l, rest) =>
          (walk leaf depth (positive ctx l) rest).bind (walk leaf depth (negative ctx l))
theorem walk_sound (leaf : Handler) (goal : (Fin 13 → ℝ) → Prop)
    (leafSound : ∀ ctx bytes rest, leaf ctx bytes = some rest → Solves ctx goal) :
    ∀ depth ctx bytes rest, walk leaf depth ctx bytes = some rest → Solves ctx goal := by
  intro depth
  induction depth with
  | zero =>
    intro ctx bytes rest hrun
    change none = some rest at hrun
    cases hrun
  | succ depth ih =>
    intro ctx bytes rest hrun
    cases hh : readHead ctx bytes with
    | none => simp [walk, hh] at hrun
    | some result =>
      obtain ⟨head, input⟩ := result
      cases head with
      | leaf => exact leafSound ctx input rest (by simpa only [walk, hh] using hrun)
      | closed kind c =>
        by_cases hc : AffineClosure.check ctx kind c = true
        · intro x hx hs hctx
          exact False.elim (AffineClosure.checkClosure_sound ctx kind c x hx hs hctx hc)
        · simp only [walk, hh, if_neg hc] at hrun
          cases hrun
      | split l =>
        cases hy : walk leaf depth (positive ctx l) input with
        | none => simp [walk, hh, hy] at hrun
        | some middle =>
          have hn : walk leaf depth (negative ctx l) middle = some rest := by
            simpa only [walk, hh, hy, Option.bind_some] using hrun
          exact combine ctx l goal (ih _ _ _ hy) (ih _ _ _ hn)
def checkBody (leaf : Handler) (depth : ℕ) (ctx : Context 13) (bytes : Bytes) : Bool :=
  decide (walk leaf depth ctx bytes = some [])
theorem checkBody_sound (leaf : Handler) (goal : (Fin 13 → ℝ) → Prop)
    (leafSound : ∀ ctx bytes rest, leaf ctx bytes = some rest → Solves ctx goal)
    (depth : ℕ) (ctx : Context 13) (bytes : Bytes) (h : checkBody leaf depth ctx bytes = true) :
    Solves ctx goal := walk_sound leaf goal leafSound depth ctx bytes [] (of_decide_eq_true h)
inductive Version where
  | v1
  | v2
def versionByte : Version → ℕ
  | .v1 => 49
  | .v2 => 50
def bodyFor (v : Version) (cell : Fin 32) : Bytes → Option Bytes
  | 79 :: 77 :: 65 :: 97 :: 102 :: ver :: xs =>
      if ver = versionByte v then do
        let (c, bytes) ← AffineCodec.readU xs
        if c = cell.val then some bytes else none
      else none
  | _ => none
def checkPacket (leaf : Handler) (v : Version) (cell : Fin 32)
    (depth : ℕ) (ctx : Context 13) (bytes : Bytes) : Bool :=
  match bodyFor v cell bytes with
  | none => false
  | some body => checkBody leaf depth ctx body
theorem checkPacket_sound (leaf : Handler) (goal : (Fin 13 → ℝ) → Prop)
    (leafSound : ∀ ctx bytes rest, leaf ctx bytes = some rest → Solves ctx goal)
    (v : Version) (cell : Fin 32) (depth : ℕ) (ctx : Context 13) (bytes : Bytes)
    (h : checkPacket leaf v cell depth ctx bytes = true) : Solves ctx goal := by
  cases hh : bodyFor v cell bytes with
  | none => simp [checkPacket, hh] at h
  | some body =>
    exact checkBody_sound leaf goal leafSound depth ctx body (by simpa only [checkPacket, hh] using h)
def fixtureLeaf : Handler := fun _ bytes =>
  match bytes with
  | 7 :: rest => some rest
  | _ => none
def fixturePacket : Bytes := [79,77,65,97,102,49,17,0,1,2,1,7,1,7]
example : checkPacket fixtureLeaf .v1 17 2 [] fixturePacket = true := by decide
example : checkPacket fixtureLeaf .v1 17 1 [] fixturePacket = false := by decide
example : checkPacket fixtureLeaf .v2 17 2 [] fixturePacket = false := by decide
example : checkPacket fixtureLeaf .v1 18 2 [] fixturePacket = false := by decide
example : checkPacket fixtureLeaf .v1 17 2 [] (fixturePacket ++ [0]) = false := by decide
example : checkBody fixtureLeaf 2 [] [0,1,2,1,7] = false := by decide
example : checkBody fixtureLeaf 2 [] [3] = false := by decide
end W113Vega13.AffineWireTree

namespace W113Vega13.CanonicalCaseTable
open scoped BigOperators
open QuadraticCertificate
set_option maxRecDepth 100000 in
theorem base_agrees : ∀ i j, FlatCases.base i j = CanonicalForms.literalForms i j := by decide +kernel
theorem strict_agrees : ∀ i, FlatCases.strict i = CanonicalForms.strictFlag i := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2400000 in
theorem region_agrees : ∀ b i j, FlatCases.region b i j = OuterForms.region b i j := by decide +kernel
set_option maxRecDepth 100000 in
theorem lower_agrees : ∀ i j, negLinear (FlatCases.low i) j = OuterForms.lowerThreshold i j := by decide +kernel
theorem valid (cell : ℕ) (strong : Bool) (w : Vertex → ℝ) (hw : Admissible w)
    (hc : InStrongCell (OuterForms.bits cell) w) :
    Valid (FlatCases.roots cell strong) (FlatVega.weights w) := by
  intro c hc0
  rw [FlatCases.roots, List.mem_append] at hc0
  rcases hc0 with hbase | hextra
  · rcases List.mem_append.mp hbase with hb | hr
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
      have hrow : (⟨FlatCases.base i, FlatCases.strict i⟩ : Constraint 13) = CanonicalForms.raw i := by
        change Constraint.mk (FlatCases.base i) (FlatCases.strict i) =
          Constraint.mk (CanonicalForms.literalForms i) (CanonicalForms.strictFlag i)
        rw [strict_agrees i, show FlatCases.base i = CanonicalForms.literalForms i
          from funext (base_agrees i)]
      change Holds (⟨FlatCases.base i, FlatCases.strict i⟩ : Constraint 13) (FlatVega.weights w)
      rw [hrow]
      exact CanonicalForms.raw_holds w hw i
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
      change 0 ≤ evalLinear (FlatCases.region (FlatCases.bit cell i) i) _
      rw [show FlatCases.region (FlatCases.bit cell i) i = OuterForms.region (OuterForms.bits cell i) i
        from funext (region_agrees _ i)]
      exact OuterForms.region_value_nonneg w hw _ (strongCell_broad hc) i
  · cases strong with
    | false => simp at hextra
    | true =>
      simp only [if_true] at hextra
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hextra
      change 0 ≤ evalLinear (negLinear (FlatCases.low i)) _
      rw [show negLinear (FlatCases.low i) = OuterForms.lowerThreshold i from funext (lower_agrees i)]
      exact OuterForms.threshold_value w hw _ hc i (List.mem_filter.mp hi).2
theorem transfer (cell : ℕ) (strong : Bool)
    (cert : AffineWireTree.Solves (FlatCases.roots cell strong) FlatCases.goal)
    (w : Vertex → ℝ) (hw : Admissible w) (hc : InStrongCell (OuterForms.bits cell) w) : SparseHalf w := by
  apply FlatVega.sparse_half_of_flat
  exact cert (FlatVega.weights w) (fun i => hw.nonneg _) (FlatVega.weights_mass w hw)
    (valid cell strong w hw hc)
noncomputable def chosen (w : Vertex → ℝ) (i : Fin 5) : Bool :=
  decide (11 / 50 ≤ pairMass w i)
theorem chosen_case (w : Vertex → ℝ) (hw : Admissible w)
    (use : InStrongCell (chosen w) w → SparseHalf w) : SparseHalf w := by
  by_cases h : ∃ i, 11 / 50 ≤ pairMass w i ∧ 1 / 2 ≤ availableMass w i
  · obtain ⟨i, hp, ha⟩ := h
    apply sparse_half_from_crown_mass (cellTemplate i) w hw ha
    change 109 / 500 ≤ pairMass w i
    linarith only [hp]
  · apply use
    intro i
    by_cases hi : 11 / 50 ≤ pairMass w i
    · simp only [chosen, decide_eq_true hi, if_true]
      exact ⟨hi, le_of_lt (lt_of_not_ge (fun ha => h ⟨i, hi, ha⟩))⟩
    · simp only [chosen, decide_eq_false hi, Bool.false_eq_true, if_false]
      exact le_of_lt (lt_of_not_ge hi)
end W113Vega13.CanonicalCaseTable

namespace W113Vega13.StrongContext
open QuadraticCertificate GraphMatrixBridge OuterForms
def flags (cell : ℕ) : List (Fin 5) :=
  (List.finRange 5).filter (OuterForms.bits cell)
def rows (cell : ℕ) : List (Linear 13) :=
  ((List.finRange 38).map CanonicalForms.literalForms ++
    (List.finRange 5).map (fun i => region (OuterForms.bits cell i) i)) ++
    (flags cell).map lowerThreshold
def form (cell : ℕ) (k : Fin (rows cell).length) := (rows cell).get k
theorem valid (cell : ℕ) (w : Vertex → ℝ) (hw : Admissible w)
    (h : InStrongCell (OuterForms.bits cell) w) (k : Fin (rows cell).length) :
    0 ≤ evalLinear (form cell k) (coordinates w) := by
  have hm : form cell k ∈ rows cell := List.get_mem _ _
  rw [rows, List.mem_append, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨j, _, e⟩ := List.mem_map.mp hm
    rw [← e]
    exact (CanonicalForms.raw_holds w hw j).nonneg
  · obtain ⟨i, _, e⟩ := List.mem_map.mp hm
    rw [← e]
    exact region_value_nonneg w hw (OuterForms.bits cell) (strongCell_broad h) i
  · obtain ⟨i, hi, e⟩ := List.mem_map.mp hm
    rw [← e]
    exact threshold_value w hw (OuterForms.bits cell) h i (List.mem_filter.mp hi).2
end W113Vega13.StrongContext

namespace W113Vega13.PolicyRadix
open AffineCodec QuadraticCertificate
def bytes : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, v => (v % 256) :: bytes k (v / 256)
def invalid (m : ℕ) : Policy m :=
  ⟨0, 0, fun _ _ => 0, fun _ => ⟨0, []⟩, fun _ => ⟨0, []⟩⟩
def policy {m : ℕ} (forms : Fin m → Linear 13) (len val : ℕ) : Policy m :=
  match readPolicy forms (bytes len val) with
  | some (p, []) => p
  | _ => invalid m
end W113Vega13.PolicyRadix

namespace W113Vega13.AffineEnergy
open scoped BigOperators
open W113Vega13.QuadraticCertificate
open W113Vega13.AffineSelectors
def sumMatrices {K : Type*} {n : ℕ} (s : Finset K) (f : K → Quadratic n) : Quadratic n :=
  fun i j => ∑ k ∈ s, f k i j
theorem eval_sumMatrices {K : Type*} {n : ℕ} (s : Finset K) (f : K → Quadratic n)
    (x : Fin n → ℝ) : eval (sumMatrices s f) x = ∑ k ∈ s, eval (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sumMatrices, Finset.sum_empty, eval, Int.cast_zero, zero_mul, Finset.sum_const_zero]
  | @insert k s hk ih =>
    have hi : sumMatrices (insert k s) f = add (f k) (sumMatrices s f) := by
      funext i j
      simp only [sumMatrices, add, Finset.sum_insert hk]
    rw [hi, eval_add, ih, Finset.sum_insert hk]
def pullback {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] (A : Quadratic n) :
    Quadratic n :=
  sumMatrices Finset.univ (fun i => sumMatrices Finset.univ (fun j =>
    if R i j then outer (A i) (A j) else (fun _ _ => 0)))
theorem eval_pullback {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (A : Quadratic n) (x : Fin n → ℝ) : eval (pullback R A) x = energy R (line A x) := by
  unfold pullback energy
  rw [eval_sumMatrices]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_sumMatrices]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · simp only [if_pos h, eval_outer, line, evalLinear]
  · simp only [if_neg h, eval, Int.cast_zero, zero_mul, Finset.sum_const_zero]
def margin {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] (D : ℕ)
    (A : Quadratic n) : Quadratic n :=
  sub (scale (D^2) (outer (fun _ => 1) (fun _ => 1))) (scale 25 (pullback R A))
theorem eval_margin {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (D : ℕ) (A : Quadratic n) (x : Fin n → ℝ) :
    eval (margin R D A) x = (D : ℝ)^2 * (∑ j, x j)^2 - 25 * energy R (line A x) := by
  simp only [margin, eval_sub, eval_scale, eval_outer, evalLinear, Int.cast_one, one_mul,
    Nat.cast_ofNat, eval_pullback, sq, Nat.cast_mul]
theorem half_of_integer_margins {K : Type*} [Fintype K] [Nonempty K] {n : ℕ}
    (R : Fin n → Fin n → Prop) [DecidableRel R] (x : Fin n → ℝ) (hs : (∑ j, x j) = 1)
    (A : K → Quadratic n) (D b : K → ℕ) (hD : ∀ k, 0 < D k) (hb : ∀ k, 0 < b k)
    (hcol : ∀ k j, 2 * (∑ i, A k i j) = (D k : ℤ))
    (hrow : ∀ k i, 0 ≤ line (A k) x i ∧ line (A k) x i ≤ (D k : ℝ) * x i)
    (hcert : 0 ≤ ∑ k, (b k : ℝ) * eval (margin R (D k) (A k)) x) :
    ∃ s : Fin n → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1/2 ∧
      25 * energy R s ≤ 1 := by
  apply half_of_mixture R x hs A (fun k => (D k : ℤ)) (fun k => (b k : ℝ) * (D k : ℝ)^2)
  · intro k
    exact_mod_cast hD k
  · intro k
    exact mul_pos (Nat.cast_pos.mpr (hb k)) (sq_pos_of_pos (Nat.cast_pos.mpr (hD k)))
  · exact hcol
  · simpa only [Int.cast_natCast] using hrow
  · convert hcert using 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_margin, Int.cast_natCast]
    have hd : (D k : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hD k))
    field_simp [hd]
end W113Vega13.AffineEnergy

namespace W113Vega13.AffineCoeffBound
open scoped BigOperators
open QuadraticCertificate AffineEnergy
abbrev Cap (q : Quadratic 13) (b : ℤ) := ∀ i j, |q i j| ≤ b
def linNorm (l : Linear 13) : ℤ := ∑ i, |l i|
def matNorm (A : Quadratic 13) : ℤ := ∑ i, linNorm (A i)
theorem norm_nonneg (l : Linear 13) : 0 ≤ linNorm l :=
  Finset.sum_nonneg fun i _ => abs_nonneg (l i)
theorem entry_le (l : Linear 13) (i : Fin 13) : |l i| ≤ linNorm l :=
  Finset.single_le_sum (fun k _ => abs_nonneg (l k)) (Finset.mem_univ i)
theorem cap_outer (l m : Linear 13) : Cap (outer l m) (linNorm l * linNorm m) := by
  intro i j
  rw [outer, abs_mul]
  exact mul_le_mul (entry_le l i) (entry_le m j) (abs_nonneg _) (norm_nonneg l)
theorem cap_add {a b : ℤ} {q r : Quadratic 13} (hq : Cap q a) (hr : Cap r b) :
    Cap (add q r) (a+b) := fun i j => (abs_add_le _ _).trans (add_le_add (hq i j) (hr i j))
theorem cap_sub {a b : ℤ} {q r : Quadratic 13} (hq : Cap q a) (hr : Cap r b) :
    Cap (sub q r) (a+b) := by
  intro i j
  change |q i j - r i j| ≤ a + b
  have h := abs_sub_le (q i j) 0 (r i j)
  simp only [sub_zero, zero_sub, abs_neg] at h
  exact h.trans (add_le_add (hq i j) (hr i j))
theorem cap_scale {b : ℤ} {q : Quadratic 13} (a : ℕ) (hq : Cap q b) :
    Cap (scale a q) ((a : ℤ)*b) := by
  intro i j
  unfold scale
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg a)]
  exact mul_le_mul_of_nonneg_left (hq i j) (Int.natCast_nonneg a)
theorem cap_sum {K : Type*} (s : Finset K) (f : K → Quadratic 13) (b : K → ℤ)
    (h : ∀ k ∈ s, Cap (f k) (b k)) : Cap (sumMatrices s f) (∑ k ∈ s, b k) := by
  intro i j
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => h k hk i j)
theorem cap_pull (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (A : Quadratic 13) :
    Cap (pullback R A) ((matNorm A)^2) := by
  have he : (matNorm A)^2 = ∑ i, ∑ j, linNorm (A i) * linNorm (A j) := by
    simp only [matNorm, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [he]
  apply cap_sum
  intro i _
  apply cap_sum
  intro j _
  by_cases h : R i j
  · simp only [if_pos h]
    exact cap_outer _ _
  · simp only [if_neg h]
    intro _ _
    simpa only [abs_zero] using mul_nonneg (norm_nonneg (A i)) (norm_nonneg (A j))
def marginBound (D : ℕ) (A : Quadratic 13) : ℤ := ((D^2 : ℕ) : ℤ) + 25*(matNorm A)^2
theorem cap_margin (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (D : ℕ) (A : Quadratic 13) :
    Cap (margin R D A) (marginBound D A) := by
  have ho : Cap (outer (fun _ => 1) (fun _ => 1)) 1 := by
    intro i j
    change |(1:ℤ)*1| ≤ 1
    decide
  simpa only [margin, marginBound, Nat.cast_ofNat, mul_one] using
    cap_sub (cap_scale (D^2) ho) (cap_scale 25 (cap_pull R A))
theorem cap_combination {K : Type*} (ts : List K) (a : K → ℕ) (q : K → Quadratic 13) (b : K → ℤ)
    (h : ∀ t ∈ ts, Cap (q t) (b t)) :
    Cap (combination (ts.map fun v => (a v,q v))) ((ts.map fun v => (a v : ℤ)*b v).sum) := by
  induction ts with
  | nil => intro i j; simp only [List.map_nil, List.sum_nil, combination, abs_zero, le_refl]
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, combination_cons]
    exact cap_add (cap_scale _ (h t List.mem_cons_self)) (ih fun u hu => h u (List.mem_cons_of_mem t hu))
def genBound {m : ℕ} (forms : Fin m → Linear 13) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (B : ℤ) : ℤ :=
  (pt.map (fun t => (t.1:ℤ)*(linNorm (forms t.2.1)*linNorm (forms t.2.2)))).sum +
  (st.map (fun t => (t.1:ℤ)*(linNorm t.2*linNorm t.2))).sum + (d:ℤ)*B
theorem cap_generators {m : ℕ} (forms : Fin m → Linear 13) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (density : Quadratic 13) (B : ℤ) (hd : Cap density B) :
    Cap (generators forms pt st d density) (genBound forms pt st d B) := by
  apply cap_add _ (cap_scale d hd)
  apply cap_add
  · exact cap_combination pt Prod.fst (fun t => outer (forms t.2.1) (forms t.2.2))
      (fun t => linNorm (forms t.2.1) * linNorm (forms t.2.2)) (fun _ _ => cap_outer _ _)
  · exact cap_combination st Prod.fst (fun t => outer t.2 t.2)
      (fun t => linNorm t.2 * linNorm t.2) (fun _ _ => cap_outer _ _)
end W113Vega13.AffineCoeffBound

namespace W113Vega13.SidonPacking
open scoped BigOperators
abbrev Q := QuadraticCertificate.Quadratic 13
abbrev L := QuadraticCertificate.Linear 13
def mark : Fin 13 → ℕ := ![0, 7, 8, 17, 21, 36, 47, 63, 69, 81, 101, 104, 106]
theorem mark_le (i : Fin 13) : mark i ≤ 106 := by revert i; decide
def slot (i j : Fin 13) : Fin 213 :=
  ⟨mark i + mark j, by have hi := mark_le i; have hj := mark_le j; omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem marks_sidon : ∀ i j a b : Fin 13,
    mark i + mark j = mark a + mark b → (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  decide +kernel
theorem slot_eq_iff (i j a b : Fin 13) :
    slot i j = slot a b ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  constructor
  · intro h
    exact marks_sidon i j a b (congrArg Fin.val h)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · apply Fin.ext
      exact Nat.add_comm _ _
def coefficients (q : Q) (k : Fin 213) : ℤ :=
  ∑ i, ∑ j, if k = slot i j then q i j else 0
def linearValue (base : ℤ) (l : L) : ℤ := ∑ i, l i * base ^ mark i
def matrixValue (base : ℤ) (q : Q) : ℤ := ∑ i, ∑ j, q i j * base ^ (mark i + mark j)
theorem pack_single (base : ℤ) {n : ℕ} (k : Fin n) (v : ℤ) :
    PackedRadix.pack base (fun i => if i = k then v else 0) = v * base ^ k.val := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [PackedRadix.pack, Fin.succ_ne_zero, ↓reduceIte,
        PackedRadix.pack_zero, mul_zero, add_zero, Fin.val_zero, pow_zero, mul_one]
    · have hz : (0 : Fin (n + 1)) ≠ j.succ := Ne.symm (Fin.succ_ne_zero j)
      simp only [PackedRadix.pack, if_neg hz, zero_add, Fin.succ_inj,
        ih, Fin.val_succ, pow_succ]
      ring
theorem pack_sum (base : ℤ) {n : ℕ} {α : Type*} (s : Finset α)
    (f : α → PackedRadix.Coeff n) :
    PackedRadix.pack base (fun i => ∑ a ∈ s, f a i) =
      ∑ a ∈ s, PackedRadix.pack base (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, PackedRadix.pack_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [PackedRadix.pack_add, ih]
theorem pack_coefficients (base : ℤ) (q : Q) :
    PackedRadix.pack base (coefficients q) = matrixValue base q := by
  unfold coefficients matrixValue
  rw [pack_sum]
  simp_rw [pack_sum, pack_single]
  rfl
theorem matrixValue_outer (base : ℤ) (l m : L) :
    matrixValue base (QuadraticCertificate.outer l m) = linearValue base l * linearValue base m := by
  unfold matrixValue linearValue QuadraticCertificate.outer
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring
theorem pack_outer (base : ℤ) (l m : L) :
    PackedRadix.pack base (coefficients (QuadraticCertificate.outer l m)) =
      linearValue base l * linearValue base m := by
  rw [pack_coefficients, matrixValue_outer]
theorem coefficients_slot (q : Q) (i j : Fin 13) :
    coefficients q (slot i j) = if i = j then q i i else q i j + q j i := by
  by_cases hdiag : i = j
  · subst j
    have he (a b : Fin 13) :
        (if slot i i = slot a b then q a b else 0) =
          if a = i then (if b = i then q i i else 0) else 0 := by
      by_cases ha : a = i
      · subst a
        by_cases hb : b = i
        · subst b; simp [slot_eq_iff]
        · simp [slot_eq_iff, hb, Ne.symm hb]
      · by_cases hb : b = i
        · subst b; simp [slot_eq_iff, ha, Ne.symm ha]
        · simp [slot_eq_iff, ha, Ne.symm ha, hb, Ne.symm hb]
    unfold coefficients
    simp_rw [he]
    simp
  · have he (a b : Fin 13) :
        (if slot i j = slot a b then q a b else 0) =
          (if a = i then (if b = j then q i j else 0) else 0) +
          (if a = j then (if b = i then q j i else 0) else 0) := by
      by_cases hai : a = i <;> by_cases haj : a = j <;>
        by_cases hbi : b = i <;> by_cases hbj : b = j <;>
        simp_all [slot_eq_iff, eq_comm]
    unfold coefficients
    simp_rw [he, Finset.sum_add_distrib]
    simp [hdiag]
end W113Vega13.SidonPacking

namespace W113Vega13.AffinePackedValue
open scoped BigOperators
open QuadraticCertificate AffineEnergy SidonPacking
theorem mv_add (base : ℤ) (q r : Q) :
    matrixValue base (add q r) = matrixValue base q + matrixValue base r := by
  simp only [matrixValue, add, add_mul, Finset.sum_add_distrib]
theorem mv_sub (base : ℤ) (q r : Q) :
    matrixValue base (sub q r) = matrixValue base q - matrixValue base r := by
  simp only [matrixValue, sub, sub_mul, Finset.sum_sub_distrib]
theorem mv_scale (base : ℤ) (a : ℕ) (q : Q) :
    matrixValue base (scale a q) = (a : ℤ) * matrixValue base q := by
  simp only [matrixValue, scale, mul_assoc, Finset.mul_sum]
theorem mv_sum {K : Type*} (base : ℤ) (s : Finset K) (f : K → Q) :
    matrixValue base (sumMatrices s f) = ∑ k ∈ s, matrixValue base (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [matrixValue, sumMatrices, Finset.sum_empty, zero_mul, Finset.sum_const_zero]
  | @insert k s hk ih =>
    have he : sumMatrices (insert k s) f = add (f k) (sumMatrices s f) := by
      funext i j
      simp only [sumMatrices, add, Finset.sum_insert hk]
    rw [he, mv_add, ih, Finset.sum_insert hk]
def policyVal (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (A : Q) : ℤ :=
  ∑ i, ∑ j, if R i j then linearValue base (A i) * linearValue base (A j) else 0
theorem mv_pull (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (A : Q) :
    matrixValue base (pullback R A) = policyVal base R A := by
  unfold pullback policyVal
  rw [mv_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mv_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · simp only [if_pos h, matrixValue_outer]
  · simp only [if_neg h, matrixValue, zero_mul, Finset.sum_const_zero]
def marginVal (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (D : ℕ) (A : Q) : ℤ :=
  (D : ℤ)^2 * (linearValue base (fun _ => 1))^2 - 25 * policyVal base R A
theorem mv_margin (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (D : ℕ) (A : Q) :
    matrixValue base (margin R D A) = marginVal base R D A := by
  simp only [margin, marginVal, mv_sub, mv_scale, mv_pull, matrixValue_outer, sq,
    Nat.cast_mul, Nat.cast_ofNat]
theorem mv_combination (base : ℤ) (ts : List (ℕ × Q)) :
    matrixValue base (combination ts) = (ts.map (fun t => (t.1 : ℤ) * matrixValue base t.2)).sum := by
  induction ts with
  | nil => simp only [combination, matrixValue, List.map_nil, List.sum_nil, zero_mul, Finset.sum_const_zero]
  | cons t ts ih =>
    rw [combination_cons, mv_add, mv_scale, ih]
    simp only [List.map_cons, List.sum_cons]
def genVal {m : ℕ} (base : ℤ) (forms : Fin m → L) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (densityValue : ℤ) : ℤ :=
  (pt.map (fun t => (t.1 : ℤ) * (linearValue base (forms t.2.1) * linearValue base (forms t.2.2)))).sum +
  (st.map (fun t => (t.1 : ℤ) * (linearValue base t.2 * linearValue base t.2))).sum +
  (d : ℤ) * densityValue
theorem mv_generators {m : ℕ} (base : ℤ) (forms : Fin m → L) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (density : Q) :
    matrixValue base (generators forms pt st d density) =
      genVal base forms pt st d (matrixValue base density) := by
  simp only [generators, products, squares, genVal, mv_add, mv_scale, mv_combination,
    List.map_map, Function.comp_def, matrixValue_outer]
end W113Vega13.AffinePackedValue

namespace W113Vega13.PackedGuardMask
def mask (bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 ^ bits + 2 ^ (bits + 1) * mask bits n
theorem guard_lt_base (bits : ℕ) : (2 : ℕ) ^ bits < 2 ^ (bits + 1) := by
  have h : 0 < (2 : ℕ) ^ bits := Nat.pow_pos (by decide)
  rw [pow_succ]
  omega
theorem mask_mod (bits n : ℕ) : mask bits (n + 1) % 2 ^ (bits + 1) = 2 ^ bits := by
  rw [mask, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (guard_lt_base bits)]
theorem mask_div (bits n : ℕ) : mask bits (n + 1) / 2 ^ (bits + 1) = mask bits n := by
  rw [mask, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt (guard_lt_base bits), Nat.zero_add]
theorem mask_implies_guards (bits n value : ℕ)
    (hm : value &&& mask bits n = mask bits n) :
    PackedRadix.checkGuards ((2 : ℕ) ^ (bits + 1) : ℕ) ((2 : ℕ) ^ bits : ℕ)
      n (value : ℤ) = true := by
  induction n generalizing value with
  | zero => rfl
  | succ n ih =>
    have head := congrArg (fun z : ℕ => z % 2 ^ (bits + 1)) hm
    change (value &&& mask bits (n + 1)) % 2 ^ (bits + 1) =
      mask bits (n + 1) % 2 ^ (bits + 1) at head
    rw [Nat.and_mod_two_pow, mask_mod] at head
    have hhead : 2 ^ bits ≤ value % 2 ^ (bits + 1) := by
      rw [← head]
      exact Nat.and_le_left
    have tail := congrArg (fun z : ℕ => z >>> (bits + 1)) hm
    change (value &&& mask bits (n + 1)) >>> (bits + 1) =
      mask bits (n + 1) >>> (bits + 1) at tail
    rw [Nat.shiftRight_and_distrib] at tail
    simp only [Nat.shiftRight_eq_div_pow, mask_div] at tail
    have ht := ih (value / 2 ^ (bits + 1)) tail
    rw [PackedRadix.checkGuards]
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply decide_eq_true
      exact_mod_cast hhead
    · simpa only [Int.natCast_ediv] using ht
def check (bits n : ℕ) (value : ℤ) : Bool :=
  decide (0 ≤ value) && decide (value.toNat &&& mask bits n = mask bits n)
theorem check_sound (bits n : ℕ) (value : ℤ) (hc : check bits n value = true) :
    PackedRadix.checkGuards ((2 : ℕ) ^ (bits + 1) : ℕ) ((2 : ℕ) ^ bits : ℕ) n value = true := by
  obtain ⟨hv', hm'⟩ := Bool.and_eq_true_iff.mp hc
  have hv : 0 ≤ value := of_decide_eq_true hv'
  have hm : value.toNat &&& mask bits n = mask bits n := of_decide_eq_true hm'
  have h := mask_implies_guards bits n value.toNat hm
  rwa [Int.toNat_of_nonneg hv] at h
end W113Vega13.PackedGuardMask

namespace W113Vega13.FastPacked
def guard (bits : ℕ) : ℤ := ((2 : ℕ) ^ bits : ℕ)
def base (bits : ℕ) : ℤ := ((2 : ℕ) ^ (bits + 1) : ℕ)
def check {n : ℕ} (bits : ℕ) (bound : ℤ) (lhs rhs : List (ℕ × PackedRadix.Entry n)) : Bool :=
  decide (0 ≤ bound ∧
    bound * ((PackedRadix.totalWeight lhs : ℤ) + (PackedRadix.totalWeight rhs : ℤ)) < guard bits) &&
    PackedGuardMask.check bits n (PackedRadix.pack (base bits) (fun _ : Fin n => guard bits) +
      PackedRadix.sumPacked (PackedRadix.entriesValue lhs) - PackedRadix.sumPacked (PackedRadix.entriesValue rhs))
theorem implies_digit_check {n : ℕ} (bits : ℕ) (bound : ℤ)
    (lhs rhs : List (ℕ × PackedRadix.Entry n)) (hc : check bits bound lhs rhs = true) :
    PackedRadix.checkPacked (base bits) (guard bits) bound lhs rhs = true := by
  obtain ⟨hb', hm⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hb, hmass⟩ := of_decide_eq_true hb'
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply decide_eq_true
    refine ⟨hb, hmass, ?_⟩
    simp only [guard, base, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    omega
  · exact PackedGuardMask.check_sound bits n _ hm
def checkMatrix (bits : ℕ) (bound : ℤ)
    (lhs rhs : List (ℕ × PackedMatrix.MatrixEntry)) : Bool :=
  check bits bound (PackedMatrix.asEntries lhs) (PackedMatrix.asEntries rhs)
theorem checkMatrix_sound (bits : ℕ) (bound : ℤ)
    (lhs rhs : List (ℕ × PackedMatrix.MatrixEntry))
    (hl : ∀ t ∈ lhs, PackedRadix.Correct (base bits) bound (PackedMatrix.entry t.2))
    (hr : ∀ t ∈ rhs, PackedRadix.Correct (base bits) bound (PackedMatrix.entry t.2))
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : checkMatrix bits bound lhs rhs = true) :
    QuadraticCertificate.eval (QuadraticCertificate.combination (PackedMatrix.asMatrices rhs)) x ≤
      QuadraticCertificate.eval (QuadraticCertificate.combination (PackedMatrix.asMatrices lhs)) x :=
  PackedMatrix.check_sound (base bits) (guard bits) bound lhs rhs hl hr x hx
    (implies_digit_check bits bound (PackedMatrix.asEntries lhs) (PackedMatrix.asEntries rhs) hc)
end W113Vega13.FastPacked

namespace W113Vega13.SidonResidual
open SidonPacking
theorem coefficient_bounds (M : ℤ) (q : Q) (hM : 0 ≤ M)
    (hEntries : ∀ i j, -M ≤ q i j ∧ q i j ≤ M) (k : Fin 213) :
    -(2*M) ≤ coefficients q k ∧ coefficients q k ≤ 2*M := by
  by_cases h : ∃ (i j : Fin 13), k = slot i j
  · obtain ⟨i, j, rfl⟩ := h
    rw [coefficients_slot]
    by_cases hdiag : i = j
    · subst j
      simp only [if_true]
      have hb := hEntries i i
      omega
    · simp only [if_neg hdiag]
      have hb := hEntries i j
      have hb' := hEntries j i
      omega
  · have empty (i j : Fin 13) : k ≠ slot i j := fun he => h ⟨i, j, he⟩
    simp only [coefficients, if_neg (empty _ _), Finset.sum_const_zero]
    omega
theorem pack_constant_guard (bits n : ℕ) :
    PackedRadix.pack (FastPacked.base bits) (fun _ : Fin n => FastPacked.guard bits) =
      (PackedGuardMask.mask bits n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change FastPacked.guard bits + FastPacked.base bits *
      PackedRadix.pack (FastPacked.base bits) (fun _ : Fin n => FastPacked.guard bits) = _
    rw [ih, PackedGuardMask.mask]
    simp only [Nat.cast_add, Nat.cast_mul, FastPacked.guard, FastPacked.base]
def maskedValue (bits : ℕ) (q : Q) : ℤ :=
  (PackedGuardMask.mask bits 213 : ℤ) + matrixValue (FastPacked.base bits) q
theorem eval_nonneg_of_mask (bits : ℕ) (M : ℤ) (q : Q) (hM : 0 ≤ M)
    (hEntries : ∀ i j, -M ≤ q i j ∧ q i j ≤ M)
    (hGuard : 2*M < FastPacked.guard bits)
    (hMask : PackedGuardMask.check bits 213 (maskedValue bits q) = true)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ QuadraticCertificate.eval q x := by
  have hb : FastPacked.base bits = 2 * FastPacked.guard bits := by
    simp only [FastPacked.base, FastPacked.guard, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hbase : 0 < FastPacked.base bits := by rw [hb]; omega
  have he : PackedRadix.pack (FastPacked.base bits)
      (fun k => FastPacked.guard bits + coefficients q k) = maskedValue bits q := by
    calc
      _ = PackedRadix.pack (FastPacked.base bits) (fun _ : Fin 213 => FastPacked.guard bits) +
          PackedRadix.pack (FastPacked.base bits) (coefficients q) :=
        PackedRadix.pack_add _ _ _
      _ = _ := by rw [pack_constant_guard, pack_coefficients]; rfl
  have hc := PackedGuardMask.check_sound bits 213 (maskedValue bits q) hMask
  have hn := PackedRadix.checkGuards_sound (FastPacked.base bits) (FastPacked.guard bits)
    (coefficients q) hbase (fun k => by
      have hu := coefficient_bounds M q hM hEntries k
      omega) (by rw [he]; exact hc)
  apply QuadraticCertificate.eval_nonneg_of_symmetric_coefficients q x hx
  intro i j _
  have hpos := hn (slot i j)
  rw [coefficients_slot] at hpos
  by_cases h : i = j
  · subst j
    simp only [if_true] at hpos
    omega
  · simpa only [if_neg h] using hpos
end W113Vega13.SidonResidual

namespace W113Vega13.PackedAffineProgram
open scoped BigOperators
open QuadraticCertificate AffineEnergy AffinePackedValue AffineCoeffBound AffineCapacity
def lhs {K : Type*} [Fintype K] (R : Fin 13 → Fin 13 → Prop) [DecidableRel R]
    (D b : K → ℕ) (A : K → Quadratic 13) : Quadratic 13 :=
  sumMatrices Finset.univ fun k => scale (b k) (margin R (D k) (A k))
def bound {K : Type*} [Fintype K] {m : ℕ}
    (D b : K → ℕ) (A : K → Quadratic 13) (forms : Fin m → Linear 13)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) (d : ℕ) (densityBound : ℤ) : ℤ :=
  (∑ k, (b k : ℤ) * marginBound (D k) (A k)) + genBound forms pt st d densityBound
def masked {K : Type*} [Fintype K] {m : ℕ} (bits : ℕ)
    (R : Fin 13 → Fin 13 → Prop) [DecidableRel R]
    (D b : K → ℕ) (A : K → Quadratic 13) (forms : Fin m → Linear 13)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) (d : ℕ) (densityValue : ℤ) : ℤ :=
  (PackedGuardMask.mask bits 213 : ℤ) +
    ((∑ k, (b k : ℤ) * marginVal (FastPacked.base bits) R (D k) (A k)) -
      genVal (FastPacked.base bits) forms pt st d densityValue)
theorem sound {K : Type*} [Fintype K] [Nonempty K] {m : ℕ} (bits : ℕ)
    (R : Fin 13 → Fin 13 → Prop) [DecidableRel R]
    (D b : K → ℕ) (A : K → Quadratic 13) (forms : Fin m → Linear 13)
    (lo hi : K → Fin 13 → Implication m)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) (d : ℕ) (den : Quadratic 13)
    (Mden Vden : ℤ) (hdB : Cap den Mden)
    (hdV : SidonPacking.matrixValue (FastPacked.base bits) den = Vden)
    (hb : ∀ k, 0 < b k) (hc : ∀ k, checkPolicy forms (D k) (A k) (lo k) (hi k) = true)
    (hguard : 2 * bound D b A forms pt st d Mden < FastPacked.guard bits)
    (hpacked : PackedGuardMask.check bits 213 (masked bits R D b A forms pt st d Vden) = true)
    (x : Fin 13 → ℝ) (hS : (∑ j, x j) = 1) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ j, 0 ≤ evalLinear (forms j) x) (hd : 0 ≤ eval den x) :
    ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1 / 2 ∧
      25 * AffineSelectors.energy R s ≤ 1 := by
  let q := sub (lhs R D b A) (generators forms pt st d den)
  let M := bound D b A forms pt st d Mden
  have hcap : Cap q M := by
    apply cap_sub _ (cap_generators forms pt st d den Mden hdB)
    exact cap_sum Finset.univ _ _ (fun k _ => cap_scale (b k) (cap_margin R (D k) (A k)))
  have hcMask : PackedGuardMask.check bits 213 (SidonResidual.maskedValue bits q) = true := by
    simpa only [q, lhs, SidonResidual.maskedValue, mv_sub, mv_sum, mv_scale, mv_margin,
      mv_generators, hdV, masked] using hpacked
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hcap 0 0)
  have hpos := SidonResidual.eval_nonneg_of_mask bits M q hM0
    (fun i j => abs_le.mp (hcap i j)) hguard hcMask x hx
  change 0 ≤ eval (sub (lhs R D b A) (generators forms pt st d den)) x at hpos
  rw [eval_sub] at hpos
  have hTot := (eval_generators_nonneg forms pt st d den x hf hd).trans (sub_nonneg.mp hpos)
  have capacity (k : K) := checkPolicy_sound forms (D k) (A k) (lo k) (hi k) x hx hf (hc k)
  apply half_of_integer_margins R x hS A D b (fun k => (capacity k).1) hb
    (fun k => (capacity k).2.1) (fun k => (capacity k).2.2)
  simpa only [lhs, eval_sumMatrices, eval_scale] using hTot
end W113Vega13.PackedAffineProgram

namespace W113Vega13.CompactAffineLeaf
open scoped BigOperators
open AffineCodec QuadraticCertificate
def mulProd {m : ℕ} (sc : ℕ) (ts : List (ProductTerm m)) : List (ProductTerm m) :=
  ts.map fun t => (sc * t.1, t.2)
def mulSq (sc : ℕ) (ts : List (SquareTerm 13)) : List (SquareTerm 13) :=
  ts.map fun t => (sc * t.1, t.2)
def mix {m : ℕ} (sc : ℕ) (p : Policy m) : ℕ :=
  p.weight * (sc / p.denominator ^ 2)
def capOK {m k : ℕ} (f : Fin m → Linear 13) (p : Fin (k+1) → Policy m) :=
  decide (∀ i, checkDecoded f (p i) = true)
def boundOK {m k : ℕ} (bits sc : ℕ) (f : Fin m → Linear 13) (p : Fin (k+1) → Policy m)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) :=
  decide (2 * PackedAffineProgram.bound (fun i => (p i).denominator) (fun i => mix sc (p i))
    (fun i => (p i).matrix) f (mulProd sc pt) (mulSq sc st) 0 0 < FastPacked.guard bits)
def maskOK {m k : ℕ} (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (bits sc : ℕ)
    (f : Fin m → Linear 13) (p : Fin (k+1) → Policy m)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) :=
  PackedGuardMask.check bits 213 (PackedAffineProgram.masked bits R
    (fun i => (p i).denominator) (fun i => mix sc (p i)) (fun i => (p i).matrix)
    f (mulProd sc pt) (mulSq sc st) 0 0)
theorem sound {m k : ℕ} (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (bits sc : ℕ)
    (f : Fin m → Linear 13) (p : Fin (k+1) → Policy m)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13))
    (hp : ∀ i, 0 < mix sc (p i)) (hc : capOK f p = true)
    (hg : boundOK bits sc f p pt st = true) (hm : maskOK R bits sc f p pt st = true)
    (x : Fin 13 → ℝ) (hs : (∑ i, x i) = 1) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ i, 0 ≤ evalLinear (f i) x) :
    ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1 / 2 ∧
      25 * AffineSelectors.energy R s ≤ 1 := by
  apply PackedAffineProgram.sound bits R (fun i => (p i).denominator)
    (fun i => mix sc (p i)) (fun i => (p i).matrix) f
    (fun i => (p i).lower) (fun i => (p i).upper)
    (mulProd sc pt) (mulSq sc st) 0 (fun _ _ => 0) 0 0
  · intro i j; simp
  · simp [SidonPacking.matrixValue]
  · exact hp
  · intro i
    exact (Bool.and_eq_true_iff.mp (of_decide_eq_true hc i)).2
  · exact of_decide_eq_true hg
  · exact hm
  · exact hs
  · exact hx
  · exact hf
  · simp [eval]
end W113Vega13.CompactAffineLeaf

namespace W113Vega13.CachedRows
open scoped BigOperators
open QuadraticCertificate AffineCapacity AffineCodec
inductive Row where
  | diag (z : ℕ)
  | raw (bits value len cert : ℕ)
structure Data where
  D : ℕ
  a : ℕ
  tags : ℕ
  extras : List Row
def atRow (p : Data) (i : Fin 13) : Row :=
  let tag := (p.tags >>> (4*i.val)) % 16
  if tag = 0 then .diag 0 else if tag = 1 then .diag p.D
  else p.extras.getD (tag-2) (.diag 0)
def digit (bits value : ℕ) (j : Fin 13) : ℤ :=
  (((value >>> (bits*j.val)) % (2^bits) : ℕ) : ℤ) - ((2^(bits-1):ℕ):ℤ)
def row (i : Fin 13) : Row → Linear 13
  | .diag z => basis z i
  | .raw bits value _ _ => digit bits value
def matrix (p : Data) : Quadratic 13 := fun i => row i (atRow p i)
def pairReader (m : ℕ) : Reader (Implication m × Implication m) := do
  let l ← readImplication m
  let u ← readImplication m
  return (l,u)
def bounds (m len v : ℕ) : Option (Implication m × Implication m) :=
  match pairReader m (PolicyRadix.bytes len v) with
  | some (p,[]) => some p
  | _ => none
def checkOne {m : ℕ} (f : Fin m → Linear 13) (D : ℕ) (i : Fin 13) : Row → Bool
  | .diag z => decide (z ≤ D)
  | .raw bits value len cert =>
    match bounds m len cert with
    | none => false
    | some (lo,hi) => checkRow f (digit bits value) lo &&
      checkRow f (fun j => basis D i j - digit bits value j) hi
theorem checkOne_sound {m : ℕ} (f : Fin m → Linear 13) (D : ℕ) (i : Fin 13) (r : Row)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (f j) x)
    (hc : checkOne f D i r = true) :
    0 ≤ evalLinear (row i r) x ∧ evalLinear (row i r) x ≤ (D : ℝ)*x i := by
  cases r with
  | diag z =>
    simp only [row, eval_basis]
    have hz : z ≤ D := of_decide_eq_true hc
    exact ⟨mul_nonneg (Nat.cast_nonneg _) (hx _),
      mul_le_mul_of_nonneg_right (by exact_mod_cast hz) (hx _)⟩
  | raw bits v len cert =>
    cases hb : bounds m len cert with
    | none => simp [checkOne,hb] at hc
    | some p =>
      rcases p with ⟨lo,hi⟩
      simp only [checkOne,hb,Bool.and_eq_true] at hc
      have hl := checkRow_sound f (digit bits v) lo x hx hf hc.1
      have hu := checkRow_sound f (upperRow (fun _ => digit bits v) D i) hi x hx hf hc.2
      rw [eval_upperRow] at hu
      exact ⟨hl, sub_nonneg.mp hu⟩
def check {m : ℕ} (f : Fin m → Linear 13) (p : Data) : Bool :=
  decide (0 < p.D) && (decide (∀ i, checkOne f p.D i (atRow p i) = true) &&
    decide (∀ j, 2 * (∑ i, matrix p i j) = (p.D : ℤ)))
theorem sound {m : ℕ} (f : Fin m → Linear 13) (p : Data) (x : Fin 13 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (f j) x) (hc : check f p = true) :
    0 < p.D ∧ (∀ j, 2 * (∑ i, matrix p i j) = (p.D : ℤ)) ∧
    ∀ i, 0 ≤ AffineSelectors.line (matrix p) x i ∧
      AffineSelectors.line (matrix p) x i ≤ (p.D : ℝ) * x i := by
  obtain ⟨hd,h⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hr,hm⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true hd, of_decide_eq_true hm,
    fun i => checkOne_sound f p.D i (atRow p i) x hx hf (of_decide_eq_true hr i)⟩
end W113Vega13.CachedRows

namespace W113Vega13.PackedAffineProgram
open scoped BigOperators
open QuadraticCertificate AffineEnergy AffinePackedValue AffineCoeffBound AffineCapacity
theorem energy_only {K : Type*} [Fintype K] [Nonempty K] {m : ℕ} (bits : ℕ)
    (R : Fin 13 → Fin 13 → Prop) [DecidableRel R]
    (D b : K → ℕ) (A : K → Quadratic 13) (forms : Fin m → Linear 13)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) (d : ℕ) (den : Quadratic 13)
    (Mden Vden : ℤ) (hdB : Cap den Mden)
    (hdV : SidonPacking.matrixValue (FastPacked.base bits) den = Vden)
    (hguard : 2 * bound D b A forms pt st d Mden < FastPacked.guard bits)
    (hpacked : PackedGuardMask.check bits 213 (masked bits R D b A forms pt st d Vden) = true)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ j, 0 ≤ evalLinear (forms j) x) (hd : 0 ≤ eval den x) :
    0 ≤ ∑ k, (b k : ℝ) * eval (margin R (D k) (A k)) x := by
  let q := sub (lhs R D b A) (generators forms pt st d den)
  let M := bound D b A forms pt st d Mden
  have hcap : Cap q M := by
    apply cap_sub _ (cap_generators forms pt st d den Mden hdB)
    exact cap_sum Finset.univ _ _ (fun k _ => cap_scale (b k) (cap_margin R (D k) (A k)))
  have hcMask : PackedGuardMask.check bits 213 (SidonResidual.maskedValue bits q) = true := by
    simpa only [q, lhs, SidonResidual.maskedValue, mv_sub, mv_sum, mv_scale, mv_margin,
      mv_generators, hdV, masked] using hpacked
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hcap 0 0)
  have hpos := SidonResidual.eval_nonneg_of_mask bits M q hM0
    (fun i j => abs_le.mp (hcap i j)) hguard hcMask x hx
  change 0 ≤ eval (sub (lhs R D b A) (generators forms pt st d den)) x at hpos
  rw [eval_sub] at hpos
  have hTot := (eval_generators_nonneg forms pt st d den x hf hd).trans (sub_nonneg.mp hpos)
  simpa only [lhs, eval_sumMatrices, eval_scale] using hTot
end W113Vega13.PackedAffineProgram

namespace W113Vega13.CachedLeaf
open scoped BigOperators
open QuadraticCertificate CachedRows
open CompactAffineLeaf (mulProd mulSq)
def mix (sc : ℕ) (p : CachedRows.Data) : ℕ :=
  (p.a * sc) / p.D ^ 2
def capOK {m k : ℕ} (f : Fin m → Linear 13) (p : Fin (k+1) → CachedRows.Data) :=
  decide (∀ i, CachedRows.check f (p i) = true)
def boundOK {m k : ℕ} (bits sc : ℕ) (f : Fin m → Linear 13) (p : Fin (k+1) → CachedRows.Data)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) :=
  decide (2 * PackedAffineProgram.bound (fun i => (p i).D) (fun i => mix sc (p i))
    (fun i => matrix (p i)) f (mulProd sc pt) (mulSq sc st) 0 0 < FastPacked.guard bits)
def maskOK {m k : ℕ} (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (bits sc : ℕ)
    (f : Fin m → Linear 13) (p : Fin (k+1) → CachedRows.Data)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) :=
  PackedGuardMask.check bits 213 (PackedAffineProgram.masked bits R
    (fun i => (p i).D) (fun i => mix sc (p i)) (fun i => matrix (p i))
    f (mulProd sc pt) (mulSq sc st) 0 0)
theorem sound {m k : ℕ} (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (bits sc : ℕ)
    (f : Fin m → Linear 13) (p : Fin (k+1) → CachedRows.Data)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13))
    (hp : ∀ i, 0 < mix sc (p i)) (hc : capOK f p = true)
    (hg : boundOK bits sc f p pt st = true) (hm : maskOK R bits sc f p pt st = true)
    (x : Fin 13 → ℝ) (hs : (∑ i, x i) = 1) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ i, 0 ≤ evalLinear (f i) x) :
    ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1 / 2 ∧
      25 * AffineSelectors.energy R s ≤ 1 := by
  have hr (i) := CachedRows.sound f (p i) x hx hf (of_decide_eq_true hc i)
  apply AffineEnergy.half_of_integer_margins R x hs (fun i => matrix (p i))
    (fun i => (p i).D) (fun i => mix sc (p i)) (fun i => (hr i).1) hp
    (fun i => (hr i).2.1) (fun i => (hr i).2.2)
  apply PackedAffineProgram.energy_only bits R (fun i => (p i).D) (fun i => mix sc (p i))
    (fun i => matrix (p i)) f (mulProd sc pt) (mulSq sc st) 0 (fun _ _ => 0) 0 0
  · intro i j; simp
  · simp [SidonPacking.matrixValue]
  · exact of_decide_eq_true hg
  · exact hm
  · exact hx
  · exact hf
  · simp [eval]
end W113Vega13.CachedLeaf

namespace W113Vega13.FiveBitIndex
def flag (c : Fin 32) (i : Fin 5) := c.val.testBit (4-i.val)
def code (b : Fin 5 → Bool) : Fin 32 :=
  ⟨(if b 0 then 16 else 0) + (if b 1 then 8 else 0) +
    (if b 2 then 4 else 0) + (if b 3 then 2 else 0) + (if b 4 then 1 else 0), by
    split <;> split <;> split <;> split <;> split <;> decide⟩
set_option maxRecDepth 100000 in
theorem reconstruct : ∀ (b : Fin 5 → Bool) (i : Fin 5), flag (code b) i = b i := by
  have ht : ∀ a b c d e : Bool, ∀ i : Fin 5,
      flag (code ![a,b,c,d,e]) i = ![a,b,c,d,e] i := by decide +kernel
  intro f i
  have he : f = ![f 0,f 1,f 2,f 3,f 4] := by funext j; fin_cases j <;> rfl
  simpa only [← he] using ht (f 0) (f 1) (f 2) (f 3) (f 4) i
end W113Vega13.FiveBitIndex

namespace W113Vega13.ChildRouter
open scoped BigOperators
open CanonicalCaseTable FiveBitIndex
abbrev SolvesCell (c : Fin 32) : Prop :=
  ∀ w : Vertex → ℝ, Admissible w → InStrongCell (OuterForms.bits c.val) w → SparseHalf w
theorem route {P : Fin 32 → Prop} (solve : ∀ c, P c → SolvesCell c)
    (w : Vertex → ℝ) (hw : Admissible w) (hp : P (code (chosen w))) : SparseHalf w := by
  apply chosen_case w hw
  intro hc
  apply solve (code (chosen w)) hp w hw
  have he : OuterForms.bits (code (chosen w)).val = chosen w :=
    funext (reconstruct (chosen w))
  rw [he]
  exact hc

/-- The easy crown branch is discharged before this finite enumeration. -/
theorem h1_of_region_proofs (solve : ∀ c : Fin 32, SolvesCell c) :
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H1 := by
  apply h1_of_sparse_half
  intro w hw
  exact route (P := fun _ => True) (fun c _ => solve c) w hw True.intro

/-- An endpoint or affine certificate may also use the ordered-energy lower bound. -/
theorem transferDense (c : Fin 32)
    (cert : ∀ x : Fin 13 → ℝ, (∀ i, 0 ≤ x i) → (∑ i, x i) = 1 →
      QuadraticCertificate.Valid (FlatCases.roots c.val true) x →
      4 < 25 * AffineSelectors.energy FlatCases.graph x → FlatCases.goal x) :
    SolvesCell c := by
  intro w hw hc
  apply FlatVega.sparse_half_of_flat
  apply cert (FlatVega.weights w) (fun i => hw.nonneg _) (FlatVega.weights_mass w hw)
    (CanonicalCaseTable.valid c.val true w hw hc)
  have eq := FlatTransport.energy_transport FlatVega.flatten Adj FlatVega.graph
    FlatVega.graph_agrees (FlatVega.weights w)
  have pull : (fun v => FlatVega.weights w (FlatVega.flatten v)) = w := by
    funext v
    simp only [FlatVega.weights, Equiv.symm_apply_apply]
  rw [pull] at eq
  change 4 < 25 * AffineSelectors.energy FlatVega.graph (FlatVega.weights w)
  rw [← eq]
  exact hw.dense

end W113Vega13.ChildRouter


namespace W113Vega13.C05
open QuadraticCertificate FlatCases
def t0 := roots 5 true
def l0 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t1 := AffineClosure.positive t0 l0
def t20 := AffineClosure.negative t0 l0
def l1 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2 := AffineClosure.positive t1 l1
def t7 := AffineClosure.negative t1 l1
def l2 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t3 := AffineClosure.positive t2 l2
def t6 := AffineClosure.negative t2 l2
def l3 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t4 := AffineClosure.positive t3 l3
def t5 := AffineClosure.negative t3 l3
def l7 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t8 := AffineClosure.positive t7 l7
def t19 := AffineClosure.negative t7 l7
def l8 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t9 := AffineClosure.positive t8 l8
def t10 := AffineClosure.negative t8 l8
def l10 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t11 := AffineClosure.positive t10 l10
def t18 := AffineClosure.negative t10 l10
def l11 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t12 := AffineClosure.positive t11 l11
def t15 := AffineClosure.negative t11 l11
def l12 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t13 := AffineClosure.positive t12 l12
def t14 := AffineClosure.negative t12 l12
def l15 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t16 := AffineClosure.positive t15 l15
def t17 := AffineClosure.negative t15 l15
def l20 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t21 := AffineClosure.positive t20 l20
def t28 := AffineClosure.negative t20 l20
def l21 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t22 := AffineClosure.positive t21 l21
def t23 := AffineClosure.negative t21 l21
def l23 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t24 := AffineClosure.positive t23 l23
def t27 := AffineClosure.negative t23 l23
def l24 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t25 := AffineClosure.positive t24 l24
def t26 := AffineClosure.negative t24 l24
def l28 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t29 := AffineClosure.positive t28 l28
def t34 := AffineClosure.negative t28 l28
def l29 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t30 := AffineClosure.positive t29 l29
def t33 := AffineClosure.negative t29 l29
def l30 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t31 := AffineClosure.positive t30 l30
def t32 := AffineClosure.negative t30 l30
def l34 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t35 := AffineClosure.positive t34 l34
def t36 := AffineClosure.negative t34 l34
end W113Vega13.C05

namespace W113Vega13.C05.N4
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4.length := ⟨by decide +kernel⟩
def p : Fin 10 → CachedRows.Data := ![⟨2,0x5485d8a6509a5daeb2b10,0x1110010002110,[.raw 2 0x15f7fd7 11 0x1930012c01271907012802]⟩,⟨2,0x7c0884e4e138f0cf68e0c,0x1100100111200,[.raw 2 0x17df57f 8 0x12d020b04012a02]⟩,⟨2,0x4d386a80d4f4cea7b4f7c,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨2,0x10d2afa73fffdebf2b170,0x1110010200110,[.raw 2 0x15f7fd7 31 0x4f130172c222b022906a02502de2407842302de221410140f078415012802]⟩,⟨2,0x2ee24bc433155cb6aa3e4,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12d02052c01fa230220021e021c681b041a360e020d028913]⟩,⟨2,0xa370380a303fab6e24b0,0x1001010121100,[.raw 2 0x1f7775f 48 0x62c012602ac230a1a78183c0e02c50d0293300b2c012707e82403c22314200a1f02b61d14190a150a12039006068719]⟩,⟨2,0xd9649aa4aa960209edc0,0x1101112001,[.raw 2 0x3f5d5fd 11 0x128021930012c01271907]⟩,⟨2,0x423be451ca40713b5f80,0x1101211001,[.raw 2 0x3f5dd7d 31 0x1280204f130172c222b022906a02502de2407842302de221410140f078415]⟩,⟨2,0x22cf28898e618f0737e18,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802013002]⟩,⟨2,0x2ed3cb6b1d99812a7cbdc,0x111001020011,[.raw 2 0x357dff5 38 0x42c012b01c823501d0a1c280e0a0d01e10f1930192d012c0126642432230a1f0a191e186413]⟩]
def pts : List (ProductTerm t4.length) := [(0x1a3260bca1cabb8cb43ed0,11,29),(0x1b364582510489db9d0ca0,12,25),(0x1b896c54784a482f82ec,14,39),(0xe01e90310950caddda8,15,34),(0x66088b490a7c7b242fc4c,16,42),(0xef49b94df198dc4a00c2,16,44),(0x6bc76bf66e0550ef8f0e,17,44),(0x48c0332626c2fdcebb8d8,18,32),(0xa01223c82c071b67a74,18,38),(0x60fb15b9c9e6c93250c8,18,43),(0xbafe8339d13123bfa60c,19,43),(0xbc82bd03ce8e04507812,19,44),(0xd135df7d7907d05dec00,20,30),(0xfa7cec51523d623bb990,20,31),(0x55b56568c24e89b4e8ee0,20,34),(0x1253c3d47cb3f301546208,20,35),(0x2feef2fbd39fc3ff88024,20,47),(0x86a9bd21af8750ebd7f0,21,23),(0x142ce1a3c45aaca421dc8,21,25),(0x2e7a81145d8e699c1b50,21,44),(0x4a6c0e32b94ad6aecaf3c,21,48),(0x99d272f7f4b91448ff78,22,31),(0x4446a39c7104777fb6dc8,22,35),(0x52b3734b708606c6595a0,23,23),(0x12b2773977965847ce1d0,24,24),(0x3f4b816d71f384f4aac,24,39),(0x97488d4ba93fcf472f414,24,45),(0x1d34c816152f9125fc50,25,29),(0x8c5f17f94993efa4cf1c,25,39),(0xa192bcc1c4701ba59d5f0,25,45),(0xc3c385854a3e866dc8cd0,25,46),(0xa6dfd0837bca2f52fd6e0,26,36),(0x347115c57f6a2a595a378,27,28),(0x3d139a8b577bab4f9d78,27,29),(0x37407ce7ea89621cb080,27,39),(0x3f3eb7a7ddc4cb3eee0,28,28),(0x10a0c9c6aabe96bb408b28,28,34),(0x2ad243fc20c87499e8538,28,47),(0xb7b3ce58991ae0fbdd68,29,29),(0x3b8add1620b49ae581858,29,30),(0x4d2d595b84f1897527ac,29,41),(0x6c6c22c00ae16f9b548,29,43),(0x42e42a4caf86b8000b6f8,30,34),(0x9d89dadab75d76ced53e0,30,36),(0x5d082f37fc2c6b5b59180,30,45),(0x13dc43db2ff9f14b2ad08,31,32),(0xa1f9e89dd0deb7dfcc8d0,31,36),(0x23a67d4e9903d199aa15c,31,42),(0xd27145844fd883e4e9a4,31,45),(0x5d37e3761b0b32b23579c,31,46),(0x2c88436c9021eebf99b0,32,32),(0x340f85cc03f3aec69568,32,44),(0x6f1ad959491902dd28d44,32,47),(0xc472b12e1aa2b972e48b8,33,35),(0x116cf2c6472a3a01f1660,34,38),(0x1fe298779c3f8066ea5e0,34,41),(0x106606f7d888c09de07d4,34,43),(0x15d43477a51c41261aaa4,35,38),(0x1a631a3d5e05de57991d8,35,41),(0x12cb648ae7faf7f62762,35,44),(0x29ad8050772652005ac98,36,38),(0x326d88e200d13de8178ec,36,41),(0x24f48c951e40beaba4fc,36,43),(0xb5c8da613b4eb45fadea,37,39),(0xa0d111474f51724744f0,37,41),(0x2aa04e5706c2257b0e162,37,43),(0x8cb5b6f31c826ea59660,38,45),(0x1c35a9228adfb4b7a7136,39,42),(0xb67957ede87eb078b3a,39,43),(0x4d9170eecfb66015668,39,44),(0xfa09b032836f0f5d86d8,40,41),(0x189f5bc5c00625e679f2,41,44),(0x818b3e7ecb4cc236520,43,43),(0x123580cd8a31decd3935,43,44),(0xeb5ec5b0202225013916,43,45),(0xca6011a6da765910a7d8,43,47),(0x3fe8bf6ac57cace6d36b2,43,48),(0x15f62c0ce616e49208ac,44,44),(0x4a4ca8342a623ddc78fe,44,45),(0x10f52fbc4ab8e69c2f837,44,48),(0xb055efa4245f54fffa074,47,47)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 1
def width : ℕ := 105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t4 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C05.N4

namespace W113Vega13.C05.N5
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5.length := ⟨by decide +kernel⟩
def p : Fin 11 → CachedRows.Data := ![⟨2,0x485fd5ad32b058e590,0x1100100111200,[.raw 2 0x17df57f 8 0x12d020b04012a02]⟩,⟨2,0x2d5961479218150a20,0x1110012000111,[.raw 2 0x15f7fd5 31 0x72c05bc2402de230421021f0419021502120210040f01d80e02ed17013002]⟩,⟨2,0x6797e58d7371eb6638,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12d02052c01fa230220021e021c681b041a360e020d028913]⟩,⟨2,0x394f2af1bb25c6ab8,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12e020130020b04]⟩,⟨2,0x158c649dedad69e990,0x102101111000,[.raw 2 0x37dd57f 8 0x130020b04012e02]⟩,⟨2,0x5e486449d882b28acc,0x1102111000,[.raw 2 0x3f5f57f 31 0x13002072c05bc2402de230421021f0419021502120210040f01d80e02ed17]⟩,⟨2,0xe6165cd9b79b37e20,0x2101111000,[.raw 2 0x3fdd57f 8 0x13002012e020b04]⟩,⟨2,0x1dfc32e1e8852a0b88,0x1000110121100,[.raw 2 0x1fd775f 23 0x12d020704042c012b01c823501d0a1c280e0a0d01e10f]⟩,⟨2,0x1ac4944cbc1af7f74c,0x1110010200111,[.raw 2 0x15f7fd5 30 0x92c012b07e82404a62307e8220a100a0f02ac0e0a0d640004a615013002]⟩,⟨2,0x1a467d24f298754d8c,0x1110210000111,[.raw 2 0x15f7fd5 10 0x12e0224020b06013002]⟩,⟨2,0xf580239b199b78de0,0x111011020011,[.raw 2 0x3575ff5 27 0x332c1a2909e2230a200a1e0a1c04881b141a02980d0aad13012d02]⟩]
def pts : List (ProductTerm t5.length) := [(0x2533cb629e8c2f94a8,0,39),(0xdf17c312bd5b727f00,11,19),(0x23846f3fc968823bbe,11,43),(0x339f6af90614702e60,12,15),(0x11e16001cfcaeebd848,12,25),(0x8dc896a700453e880,12,38),(0x35f69efd9446d08f6,12,43),(0x1085c0f9a875c666f0,13,18),(0x90fcd90c5d4b949b4,13,44),(0xada34172cf4d760a30,14,14),(0xb76b3ceba9aa397a2,14,43),(0x4ff7294b3e8edc42d0,14,45),(0x1b857739ae73259dd8,14,46),(0x1c03747c11e15c1e0,15,18),(0x68d28b4eea521dab8,15,44),(0x108865df4898c1a0b38,15,46),(0x12baa75863ec4151a,16,43),(0x11acdf2751bea013f4,16,44),(0x19014d805eb0430fe8,16,46),(0x1134d558fda23ae0bc,17,44),(0x5a454632013a8f590,18,19),(0x4cc7f773bc4ec80b88,18,25),(0x610d37ec087c24ccc0,18,32),(0x29822096e72b19c10,18,41),(0x3639212dbb835062,18,43),(0x12f1b1c77358c4c7c,19,44),(0x3596916ea242f06800,20,34),(0x19419afc09ac332d0c0,20,35),(0x2b024f77c4e067c20,21,44),(0x1deeef4ea09affe968,22,25),(0x16aa13866c525485fd0,24,35),(0xce3613e14f2a16d0,24,39),(0x288cfe12d0ecf77460,24,45),(0x4d117301af877adf0,25,25),(0xe8429adb2a1f2a54,25,39),(0x1b38b687d7537ca58,25,41),(0x66b2327abad275f28,25,44),(0x322687027d3a281998,25,45),(0x1a94313e1e1896b9010,25,46),(0x1801b7b8da76432f328,26,34),(0x2b640c18e8b49dcea38,26,36),(0x3ca5cf8dfca3a0534,26,44),(0x119fe6918dfc8e31e60,27,34),(0x10842f103a0fa3b908,27,39),(0x3217da05e3dc087c28,27,47),(0x15afca90ca01f1e3958,28,34),(0x4569764c9f6f38d9e0,28,47),(0x37274e93b611dc6920,29,29),(0x2afc742508f2d9fbf0,29,31),(0x13624af7bfda6136e08,29,35),(0xabd581ef9f80d684,29,43),(0x84210381334281cc08,30,36),(0x275e67c4cdbe13298,30,44),(0x50225a781948f8e20,31,31),(0x2a1dcad21b933e89978,31,36),(0xa1ae5d6fc1f4c2a410,31,46),(0x4ac8bae29230b2ac,32,43),(0x1edc95af35f3ca3c8,32,44),(0x1817c94056ccd558ca0,33,34),(0x865f968ebdfc5c37b0,33,36),(0x4753b5a06e409fdb8,33,44),(0x166ac01c353e6bd0ac,34,38),(0x1aadf7af0136d67c74,34,39),(0xb185ecb4dbabf34d4,34,41),(0x26568a0242c3b0f824,35,39),(0x2b32865a28489f99b8,35,41),(0x60d6b9a083e96c7434,36,38),(0x133ccfeeea98b750c,36,39),(0x670721101cd6b19f30,36,41),(0x2704a96004e9383c54,36,43),(0x1f05e11d64f5d7c4b8,37,38),(0x3b4d5bece1f7fe1889,37,43),(0x460e57c6395eec400,38,45),(0xe6090006bf27edb0c,39,42),(0x1aa7d337029d9789,39,43),(0x7211ab8c2ab09d12,39,44),(0xb592fea77a5563e8cc,40,47),(0x11cba0896448a537b,43,43),(0x10289b0fd82d6fe9f,43,44),(0x25fef45ba3c88563cc,43,45),(0x1e6116b7a0115937ce6,48,48)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 1
def width : ℕ := 94
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t5 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C05.N5

namespace W113Vega13.C05.N6
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6.length := ⟨by decide +kernel⟩
def p : Fin 18 → CachedRows.Data := ![⟨2,0xac5d4abf9711f59624c4,0x1100100111200,[.raw 2 0x17df57f 8 0x12d020b04012a02]⟩,⟨2,0x54996c8ec9300a205b06,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12d02052c01fa230220021e021c681b041a360e020d028913]⟩,⟨2,0x168383a797f01b21b02,0x1100102111000,[.raw 2 0x17df57f 15 0x192f012c01273224320b190b012a02]⟩,⟨2,0x287167cec142b6da1a8a,0x1101002111000,[.raw 2 0x177f57f 15 0x192f012c0127320b1909012a022404]⟩,⟨2,0x61857a8f538b37c8625a,0x1001001210001,[.raw 2 0x1f7ddfd 30 0x12f021e2c012b01290baa2202b61e141c02b61b141a02c0100a0f0c8e15]⟩,⟨2,0x54dec823ac0fbdc73f6,0x1101001210001,[.raw 2 0x177ddfd 17 0x12f020b04012c192a012732243222190b]⟩,⟨2,0x5292d116094f109217da,0x1001001120001,[.raw 2 0x1f7d7fd 27 0x12f02332c102b132903271e2102de1b1e1a01a01001be0f06eb13]⟩,⟨2,0x3f60c59d90fab26a1ec2,0x2011010000111,[.raw 2 0x3d77fd5 15 0x12e02192f012c01273224320b190b]⟩,⟨2,0x127b00cf1cac03e78316,0x2111010000111,[.raw 2 0x3577fd5 15 0x12e020b04192f012c012732241909]⟩,⟨2,0x3e780318f9703a658526,0x1001010121100,[.raw 2 0x1f7775f 32 0x62c012602ac230a1a78183c0e02c50d012c78243c230221181d0a0e020d410f]⟩,⟨2,0x2820c66f79e64eeaa736,0x1101001120001,[.raw 2 0x177d7fd 32 0x12f020b04322e1f2c0b2b01e12a0729642504a62464225a1b4614460f03c217]⟩,⟨2,0x1c5d8000432435fe1438,0x111001020011,[.raw 2 0x357dff5 23 0x42c012b01c823501d0a1c280e0a0d01e10f012d020704]⟩,⟨2,0x207ea19539b0223398fc,0x110110201110,[.raw 2 0x35d7f57 30 0x1e2c012b01290baa2202b61e141c02b61b141a02c0100a0f0c8e15012f02]⟩,⟨2,0x38788cf53c243e6d8be4,0x110112001110,[.raw 2 0x35d7f57 19 0x32c032b0229022702261925321f7d0f012f02]⟩,⟨2,0x29d0005431102c686c4c,0x2010110001110,[.raw 2 0x3dd7f57 15 0x192e012c012732241909012f020b04]⟩,⟨2,0x1885e4d9bcb66229c804,0x111011000211,[.raw 2 0x3575ff5 25 0x52c01fa230220021e021c681b041a360e020d028913012d02]⟩,⟨2,0xc4ce1b28f89e0d4402c,0x10112001110,[.raw 2 0x3dd7f57 15 0x12c192a012732241909012f020b04]⟩,⟨2,0xabe264ac806ad5a4398,0x111011020011,[.raw 2 0x3575ff5 27 0x332c1a2909e2230a200a1e0a1c04881b141a02980d0aad13012d02]⟩]
def pts : List (ProductTerm t6.length) := [(0x6c883631e14acd9894e0,11,43),(0x37b713a6e9677bce3ab8,13,16),(0x3907ea1def973b7b218,13,44),(0x4c3da0de05b6ab94b810,14,14),(0x1d0904fe3b0378667f8,14,15),(0x3c47495e859be74b8618,14,16),(0x43b3f3c3436052597ab4,14,18),(0x110883eff4cbaa0f4ef0,14,44),(0x9e86fe7297c055fb6d98,15,16),(0xcdd828dfaf2248e4bf10,16,34),(0x396e56bd7f0e4e1f968,16,43),(0x26a4d7f4b034c1539b32,16,44),(0x77c7784c44c88fda3e5a,16,46),(0x162f04df2b0efab4d0cc,17,44),(0x3326e145d3b0fd018f6c,18,29),(0x22df5e72c4d056db7f4,18,38),(0x25c5415947e7b00205c,18,44),(0x18fd017aed10e633c48c,19,34),(0x285d790de038c9643e,19,43),(0x8780738bed7ab3faff96,19,47),(0xa3a9ef43e6b96e714924,20,34),(0xf68e239878db0cf173bc,20,35),(0x8e386a7805ddd96f606,21,44),(0x13760b531bbf86df844c6,21,46),(0x1b0d107843e658128ae54,22,36),(0xbf14db128120893b0a,22,41),(0xf118c7123402d772b64e,22,46),(0xc38744accedf5268f852,23,37),(0xd3dad8af31f19fbbb76,23,42),(0x58f36cea2f544e4883a0,24,24),(0xe81a7c8e6b63c7250c48,24,34),(0x98ffb66c2906e59b4f44,24,35),(0x72c8eec976c7657b3d00,24,40),(0x55f1325640356ad21cc,25,25),(0x15bdfecae8e69fbfdd6,25,43),(0xd892a2cb916b675df6a4,25,47),(0x12efc04ffc4043dde64e,26,44),(0xbc87088c71225bec242c,27,31),(0x200fdb338e93c7e9ac5a,27,39),(0x31c68ef4266d9672d48ec,28,36),(0x349d6b8fe93c532bcd70,29,29),(0x13ab9f89d48a349a2394,29,31),(0x22bb1a92fc94e8a5bfe0,29,32),(0x918402c5a8584666718,29,41),(0x7a0c6cc503f6b251d654,30,37),(0x4c949ca8cf5594b3d0a,30,39),(0x11adc737470c42544f68,30,44),(0x9cc360aab1e85ac5d07c,30,46),(0x21d6b1805c60522dfbac,32,46),(0x1fcb1eeaf4bd190d60d84,33,34),(0x2fdf4465577201cd25c0,33,37),(0xdfff42f60011ebe96d6,33,44),(0x25b6db45e262b286369e,34,38),(0x6bc690c0f261e4982774,34,39),(0x7429ed2cdfca27629196,34,41),(0x33f3386c2d8d5fc5011c,34,43),(0x3bb7b81b4343cd920872,35,39),(0x6de258b179c9b79dfd64,36,38),(0xc1111389806820cdcda,36,39),(0xb191c0260304f0867fa,36,41),(0xa9d85c4e5212a1148fe2,36,43),(0x2b8660916c3809716997,37,39),(0x3503bdb9a0dcfcfc8a0d,37,43),(0x68f4be6eed2cfbf92b,38,44),(0x28fd94c181b75ff7b3a8,39,42),(0x1f1f2fc383d33766700,39,43),(0x14903292f2ae39a483d,39,44),(0x1e4f3870bf1411784e61,39,47),(0x1695e7303e09ea74e0,41,43),(0x1cd56987a4afe5fc411,41,44),(0x1642c4ab522969d0dc90,41,46),(0x1003c485ff6ad825738,41,47),(0x1ea4b7f7007fb891ca8,43,43),(0x137a535747eef6005d7e,43,47)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 2
def width : ℕ := 102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t6 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C05.N6

namespace W113Vega13.C05.N9
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9.length := ⟨by decide +kernel⟩
def p : Fin 18 → CachedRows.Data := ![⟨2,0x4fa7801d01e21cbe3dac86,0x1002100111000,[.raw 2 0x1fdf57f 25 0x13002052c01fa230220021e021c681b041a360e020d028913]⟩,⟨2,0x2c6773c0d9191036eba86,0x1100100111200,[.raw 2 0x17df57f 8 0x12d020b04012a02]⟩,⟨2,0xde27f414d5fcac8abbb5c,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12d02052c01fa230220021e021c681b041a360e020d028913]⟩,⟨2,0x189e227a899d008568435e,0x1100100121100,[.raw 2 0x17df75f 13 0x12d020b04012c192a01291907]⟩,⟨2,0x43566a2f642f3070811354,0x100102111000,[.raw 2 0x37df57f 25 0x12e022830052d022c2d2a5a24021d021714150214280e6415]⟩,⟨2,0x13e91d9f862849dd0372aa,0x100101211000,[.raw 2 0x37ddd7f 23 0x12e020530052d0a2a0a241e2202160215040e020d1413]⟩,⟨2,0xbd1f6e4a02c365262932e,0x1102111000,[.raw 2 0x3f5f57f 35 0x130012e012a06072c05bc2402de230421021f0419021502120210040f01d80e02ed17]⟩,⟨2,0x3a65c41fb0a258a5991e0,0x1000110121100,[.raw 2 0x1fd775f 23 0x12d020704042c012b01c823501d0a1c280e0a0d01e10f]⟩,⟨2,0x105a50d0a6d4da7814be6e,0x1011010200111,[.raw 2 0x1d77fd5 23 0x530052d0a2a0a241e2202160215040e020d1413012e02]⟩,⟨2,0x4b04755b7835c9ed69624,0x1110010200111,[.raw 2 0x15f7fd5 34 0x92c012b07e82404a62307e8220a100a0f02ac0e0a0d640004a6150130012e012a06]⟩,⟨2,0x468019177bb9e254b648c,0x1110012000111,[.raw 2 0x15f7fd5 35 0x72c05bc2402de230421021f0419021502120210040f01d80e02ed170130012e012a06]⟩,⟨2,0x23ee5321b8e5ab48490f2,0x1011012000111,[.raw 2 0x1d77fd5 25 0x2830052d022c2d2a5a24021d021714150214280e6415012e02]⟩,⟨2,0xca53a373a5e1a0f8cc7b2,0x110011002111,[.raw 2 0x35f5fd5 28 0x72c02de23042001921f021e041a02160212480e040d02ed15013002]⟩,⟨2,0xdf639db148dc3f6d5790e,0x110211000111,[.raw 2 0x35f5fd5 33 0x92c012b089a2403f4230a20141f01dc1b0a190a0f640e0a0d320004d819013002]⟩,⟨2,0x1040c234ac43d041e53a8c,0x111001020011,[.raw 2 0x357dff5 23 0x42c012b01c823501d0a1c280e0a0d01e10f012d020704]⟩,⟨2,0x161835b47650f11fc3dbc,0x10112000111,[.raw 2 0x3dd7fd5 30 0x12a02240403f43003f42e0b2c012704a6230a120a1102ac0e0a0d04a613]⟩,⟨2,0x71d77397e42a0a0c6f940,0x11011000211,[.raw 2 0x3d75ff5 8 0x12a02012d020b04]⟩,⟨2,0x9f549d519fd0197cb7f0,0x1101211000,[.raw 2 0x3f5dd7f 34 0x130012e012a06092c012b07e82404a62307e8220a100a0f02ac0e0a0d640004a615]⟩]
def pts : List (ProductTerm t9.length) := [(0xaffd4133386ddd15ce0e4,0,16),(0x1bf0e1291634110802d30,0,39),(0x1b5a6790c8375fc90ff4ce,0,41),(0x1ef9c986e4daf3e2cb1444,13,13),(0x37090878d038c22319760c,13,14),(0x2552e075312bd66a20b6e,13,44),(0x36877d9f76fcf72fdca648,13,45),(0x559bbdaf7a37093382adb0,14,14),(0x2312272543652a4bedf4,14,38),(0xc4e9288f257bf259c7bb6,14,43),(0xa264a640315e38da10866,14,45),(0xe7ec25eae865f79c5a394,15,15),(0x3e22f6693702ea57affb4,16,28),(0x871149e590710a29558,16,31),(0x1023d15c4c22e2c34323f0,16,33),(0x36f38dd41e27ddc6b5eca,16,44),(0x2ed35803b1bc6b80c6fc2,17,43),(0x4309afdd162e94ddf707b6,17,46),(0x159be5b0c605f413276350,18,18),(0x27200d1ce2ccdf31ce3c,18,43),(0x94b13da706346c50761ca,18,44),(0x18a7c9a77a6eb5f0d6aa86,18,46),(0x11486023b6b0914bed762,19,44),(0x166d2b7fb559583ed93108,20,25),(0xb762f309213a959d9b6478,20,34),(0xe3d9360f3b569dde9eac8,21,21),(0xd6379a2c42712a8eec4a,21,43),(0x18497a40375a7427fb9d4,21,44),(0x201b509d5b408f3573c588,21,45),(0x11441160caf26c7815efdc,22,36),(0xddffd303f3b2b87f8906,22,44),(0x136aed00e130e93b66fe84,23,34),(0xf1d417662293b1c7cfe4,23,41),(0x16f01c0474548affc06000,24,24),(0x55e42d86c5e9c2136e0b4,24,27),(0x15be41836df5f61eb5994,24,43),(0x167390377f436569e7a4e0,24,46),(0x905bb592327cd21905d6,25,38),(0x3c1017441838f0c8590e,25,39),(0x36f42d445d74f1cc05294,25,41),(0x205412ba5b27a62f5bf60,25,43),(0x1170a31e0266a449825c5b4,26,34),(0x123a54bc7c10a962a830978,26,36),(0x64b434e400f172b881f52,26,44),(0x43cd05a799e618798acd0,27,27),(0x1a3056365fa3c677d0e7fc,27,46),(0xc18eaf3aca349293869a2,27,47),(0x8318e435747eb30416ae8,28,29),(0x51762a4d6a2c2f873d770,28,41),(0x10ceb1f2b58304d3ed208,28,43),(0x1ca02bed856941bcb14ee2,28,48),(0x223852810a398b8e376974,29,30),(0x373ae86680e4fe8029392,29,43),(0x9199fb0809d1a5b8a7106c,30,36),(0xab8ce298a5072caa96be,30,44),(0x3ae70e70789fd6ac60d4e8,31,34),(0xa2df32e21bfee30147d6,31,41),(0x8ac92a582ff75687bcdf0,32,33),(0x57efd83425b831d3792c,32,41),(0xa1fe2b0226cb56d00d66,32,44),(0xdcf605861164cce8d41054,33,34),(0xc12676ae73add651aa4fa0,33,36),(0x1cd5624a56c58c32047b2,33,41),(0x619ffff353bcdfe0c9368,33,44),(0x146ecbff29426c48c3024e,34,39),(0x829f435314a9f7a9f34e0,36,39),(0x2f8160ad70d80a8a163a,38,43),(0x44aff44307d27d876f4d6,38,45),(0x79fdd8b30d2dc04d0e28,39,44),(0x5887207caa83c1a0e7dcb,39,45),(0xb3891592772a015898cad,39,46),(0x536051adb4a535426b3b2,39,48),(0xf741d409685d991495378,41,42),(0x85bfa32f28e9e76951a,41,44)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 2
def width : ℕ := 109
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t9 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C05.N9

namespace W113Vega13.C05.N13
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13.length := ⟨by decide +kernel⟩
def p : Fin 24 → CachedRows.Data := ![⟨2,0x6b0d7a4ec412f67d8ef95e,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13302072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x2f96196ba50d48b29c54a8,0x20110101100,[.raw 2 0x3fd775f 29 0x13302092c012b03c2230a2001be1d0a160a125a0e140d07b60c03f415]⟩,⟨2,0x1a1311edd7f0019875cebe,0x1100100111200,[.raw 2 0x17df57f 8 0x12d020b04012a02]⟩,⟨2,0x2b3234a465c4e81e1de1f8,0x1001102111001,[.raw 2 0x1f5f57d 8 0x128020c04013102]⟩,⟨2,0x2efcce41c9078137611f6,0x1102111001,[.raw 2 0x3f5f57d 8 0x128020131020c04]⟩,⟨2,0x38659f8ad8d6c89335d30,0x1020110101100,[.raw 2 0x1fd775f 23 0x133020c04042c012b01c823501d0a1c280e0a0d01e10f]⟩,⟨2,0x6cf8f8de9d29436a2fe48,0x10110101200,[.raw 2 0x3dd777f 23 0x133025032032b0221021a02131e120211220e200d5513]⟩,⟨2,0x182630933f7c3de645bd3e,0x1100100121100,[.raw 2 0x17df75f 13 0x12d020b04012c192a01291907]⟩,⟨2,0x509e105b7f2e374be5f8fa,0x100102111000,[.raw 2 0x37df57f 8 0x12e02012a020c04]⟩,⟨2,0x4cae9e59b086eabb471280,0x1000110121100,[.raw 2 0x1fd775f 46 0x193314300f2e232d022c64241e220e191c1804120410040f160e691b042c012b01c823501d0a1c280e0a0d01e10f]⟩,⟨2,0x612011c01990cf40f70e06,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1310222020c06012802]⟩,⟨2,0x1284dd17f0f9a3d26ceb1a,0x1011010200111,[.raw 2 0x1d77fd5 19 0x533052d0a22021d02190216040e0a0f012e02]⟩,⟨2,0x3b3d269a7f6c42f98efbc8,0x110012000110,[.raw 2 0x35f7fd7 8 0x131020128020c04]⟩,⟨2,0x558cc224e45fd6067f9056,0x100111200,[.raw 2 0x3fdf57f 22 0x13202022901260a210a1f0a1a0a160a11420e01a511]⟩,⟨2,0x2835e362d20fd65131711e,0x1000100111200,[.raw 2 0x1fdf57f 19 0x12d020531012c3223021c161b021a0c0e3c0f]⟩,⟨2,0x107eb54b68ddcb55fb1a20,0x1001100111201,[.raw 2 0x1f5f57d 21 0x532052d021d021802160212020e0a000a11013102]⟩,⟨2,0x2492d971e62dc6655bf6b6,0x1101211001,[.raw 2 0x3f5dd7d 10 0x1280201310222020c06]⟩,⟨2,0x19ccaf7c5f8fe588dcb594,0x11012000111,[.raw 2 0x3d77fd5 8 0x12a02012e020c04]⟩,⟨2,0x1bd9a89e34aec241734588,0x110011000211,[.raw 2 0x35f5ff5 8 0x13002012d020904]⟩,⟨2,0xef4fffdfc74a93bfb6650,0x111011000211,[.raw 2 0x3575ff5 19 0x531012c3223021c161b021a0c0e3c0f012d02]⟩,⟨2,0x19eb6dce4e0a0a42f32aba,0x1101001010211,[.raw 2 0x177ddf5 23 0x5032032b0221021a02131e120211220e200d5513013302]⟩,⟨2,0xc095816a23ddc0284dbc6,0x1000100121101,[.raw 2 0x1fdf75d 15 0x12d0200041931012c012932091909]⟩,⟨2,0x49d46d7e6c6d4df7d25bbc,0x121001010011,[.raw 2 0x377ddf5 23 0x42c012b01c823501d0a1c280e0a0d01e10f0133020c04]⟩,⟨2,0x5db933433a54225f676b8,0x111001020011,[.raw 2 0x357dff5 46 0x42c012b01c823501d0a1c280e0a0d01e10f193314300f2e232d022c64241e220e191c1804120410040f160e691b]⟩]
def pts : List (ProductTerm t13.length) := [(0xce56e7ea43b91401cbb42,0,41),(0x2de7a527eec61eeef071e4,11,43),(0x1e381000bb50ae7cb71428,13,13),(0x2dac1d3370bd6107b02c08,13,14),(0xfba079546e7437ab5d9aa,13,44),(0x9bb3e1e130c31e51e8d2f0,14,14),(0x26383f060697ec0343fb80,14,16),(0x2b82f5baa3a193da5c850c,15,16),(0x5af58a26099a942faecd2,15,44),(0x4e5c0fb31225dfe4f6af7c,16,16),(0x5426465f67d982a75224f8,16,22),(0xc876fce3da67ac75a0724,16,43),(0xd4d64943003ae0281ae66,16,44),(0x60e44392c70ce4fb024f84,16,48),(0x32bf7c825380ca705681dc,17,18),(0x10c3bd4ab7749eb74fb6a,17,43),(0x296b0911413771b00ef97c,18,18),(0x9efa2939d560f87f924d98,18,19),(0x1bea5ac54c3a2dbdb25c54,18,25),(0x187b5216d3c42b054a3f34,18,28),(0xa4aca60772e4fa04166c0,18,32),(0x24fdf9840a12044772616,18,43),(0x13dcf1799c9cf289f9a496,18,44),(0x11f962291d1406e0f785b0,19,43),(0x84a222b607231e22e1662,19,44),(0x4ddab27aa644cf5fd26508,21,23),(0x237bd80f19eafb2a8c5874,21,24),(0x1ce224879015cadd9966e8,22,23),(0x750fcac0e3868f84c0600,22,24),(0x10842ac56cbd3138aa04688,22,36),(0x16aa94c14ebf18b4f974e,22,44),(0x7447abb14be37bebc2103c,22,47),(0x43ac1e7ba370e82d806fe8,23,25),(0x63b803adddf29cc400fbc8,23,50),(0x1a51fbb6bb3ea5464597c4,24,25),(0x18227a1458c53062debcaf4,24,35),(0x8f6bfa957405947a11abc,24,43),(0x8533118ee18b76b8b9dee,24,44),(0x599060b76e4cacc8a6af4,25,39),(0x6fd0486404682ceaaed72c,26,34),(0x30c22faf9b1e3791ae32c,26,43),(0x2cf81bcd58ebb1c235fae,26,44),(0x441cc7c5ae8f58c8ea496,27,43),(0x29acbd20bcd75ae41e0424,28,36),(0x4cb7aba2dbf0e5c211ae28,28,46),(0x471648e969a8cc4eb50ac4,29,29),(0x6b0bbf8caec25d8e8904c,29,39),(0x2a9dc24a3a810f3ba7d2,29,41),(0x4b68306e0bda72d2186,29,44),(0xd5080a6ce864f92c46a4c,31,48),(0x214b01e690ac1c28b3c3954,32,36),(0x144ddc64474a09e1aeac62a,32,47),(0xec927632772f076f62d00,33,47),(0x1915fdde9d0b35f199cd54,34,38),(0x21ed1b288d0f7d52713bf8,34,41),(0xb681269854a40c57848c0,36,38),(0xcc151784162fa8bc0a375,37,39),(0x28333b694ef22b5da54bc7,38,50),(0x38bf7488784ab6609269,39,39),(0x16a5ef1ba25c94c1f646,39,43),(0x3424b5f3e4ddd4e46f0f3,39,46),(0x2e742165afbf97168b10f,39,49),(0x12899d815db2fa95d6f,41,44),(0x2f1da33bae07fa801dd51,41,47),(0x9f521ce71b52cb437f1,43,43),(0x684b720948520957887a,43,46),(0x1dc33e267476deafa6211,43,49),(0x36aeecde08b7d41757c9,44,44)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 2
def width : ℕ := 110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t13 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C05.N13

namespace W113Vega13.C05.N14
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14.length := ⟨by decide +kernel⟩
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2e8f3427a41415bb258f08,0x1100102111000,[.raw 2 0x17df57f 8 0x12e020c04012a02]⟩,⟨2,0xbe917d89af49dfbebe6894,0x1100100111200,[.raw 2 0x17df57f 8 0x12d020b04012a02]⟩,⟨2,0x3a5f2ad565e0fd1c32c5cc,0x1001102111001,[.raw 2 0x1f5f57d 8 0x128020c04013102]⟩,⟨2,0x3587c19f6b9b249bedd782,0x100100111200,[.raw 2 0x37df57f 10 0x132020b04012a020c04]⟩,⟨2,0xd59a43c3bbd40e4fe8d9a,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12d020904013002]⟩,⟨2,0xa38866b0a66ba38ba30758,0x100102111000,[.raw 2 0x37df57f 8 0x12e02012a020c04]⟩,⟨2,0x96fee965896f0fd6d18e7c,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1310222020c06012802]⟩,⟨2,0x3ffe66bbc70899e88520ac,0x100101211000,[.raw 2 0x37ddd7f 10 0x12e02012a0222020c06]⟩,⟨2,0x811d7ca28f0eaa00a2884c,0x110012000110,[.raw 2 0x35f7fd7 8 0x131020128020c04]⟩,⟨2,0x8f07665f6c6a6aa660b01e,0x10110101120,[.raw 2 0x3dd775f 15 0x12c192a012732243222190b013302]⟩,⟨2,0x30051c5add5a6f58282728,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12a0222020c06012e02]⟩,⟨2,0x1937c962303ef647b64800,0x1001100111201,[.raw 2 0x1f5f57d 21 0x532052d021d021802160212020e0a000a11013102]⟩,⟨2,0xca798bf3ea567cbc555120,0x100111200,[.raw 2 0x3fdf57f 22 0x13202022901260a210a1f0a1a0a160a11420e01a511]⟩,⟨2,0x5b260d2b0e009bba5cb11a,0x1000110121100,[.raw 2 0x1fd775f 42 0xa300a2d012c5a2428230219161802170210020f080e4117042c012b01c823501d0a1c280e0a0d01e10f]⟩,⟨2,0xdd2a8876ee620297be9b4,0x1101211001,[.raw 2 0x3f5dd7d 10 0x1280201310222020c06]⟩,⟨2,0x1004d3b601f8713e93403e,0x10110121100,[.raw 2 0x3dd775f 31 0x293320e2c02de2a042901af2501fa2401fa22141f14165a0f039015013302]⟩,⟨2,0xad68c7b9ddf9f54f25a8f0,0x1101001010021,[.raw 2 0x177ddfd 15 0x13302012c192a012732243222190b]⟩,⟨2,0x4c6224ce72363144ca325c,0x1111011000211,[.raw 2 0x1575ff5 22 0x22901260a210a1f0a1a0a160a11420e01a511013202]⟩,⟨2,0x2435a72298ac19c8ed4154,0x111001020011,[.raw 2 0x357dff5 42 0x42c012b01c823501d0a1c280e0a0d01e10f0a300a2d012c5a2428230219161802170210020f080e4117]⟩]
def pts : List (ProductTerm t14.length) := [(0x471216f1e0f77817689808,12,41),(0xf404960152142c344ec01c,14,14),(0x44f8b3475ead71e22240a0,14,29),(0x3338c96df9e5bd00aa850a8,15,34),(0x2d31c87127946479a3b3aa,15,44),(0x31c9580f1e9af6871f1a0,16,22),(0xf9362beb511a05f47308a,16,44),(0x886e6a359ab67eeb352f94,16,47),(0x3654d0c2ec0777506a8342,17,50),(0x25c18c45d4be1d84c8c6f0,18,21),(0x1d50735e01303b1452f1c4,18,28),(0x5ea00dbbb3bae8d5f93a2c,18,29),(0x35cf3682de1c52cae60638,18,32),(0x48cab72a3d738efec565a,18,41),(0xa9e87adf40f576918a8e4,18,44),(0x11dd3bb1891e08f6d0d1ed6,18,45),(0x8893d8bbd29540fff75694,19,45),(0x125d239df2175128349d714,20,22),(0x1baaba69a5c8b067ee0184c,20,34),(0x1c735df158b2cf05068e368,21,36),(0x1010b6ce4adce3069ec3b40,22,23),(0xb4c046dc3e0ed203f893f4,22,36),(0x22db799b890e80d13dd842,22,47),(0x1414e0511d7d2e6150ba98,23,25),(0x78ffb79d00b27c12fc9cc,23,37),(0xe3aef330a60c951db02e8c,23,40),(0x1b944acee1e08fb8725d8d6,23,50),(0x325d0f064a9cca0ccbd9c,24,24),(0x5369ca507401386c61a610,24,25),(0x2ec4424d5c6f3f0ab32a8,24,44),(0xb741ed5dc04ee5b8607754,24,50),(0x1578919e6b96ef1b6ee5aae,25,37),(0x8f77ecd415e5d0aef5042,25,39),(0x741fc2180411b8863a254,25,44),(0x2383567360972d2e1f9870,25,50),(0x6784e3e74dc6218507b5d0,26,34),(0x3137146d049bfa13a9eb7d0,26,36),(0x15aee6e6bf6d9029879079a,27,37),(0x460f9fb28223278081e88,27,39),(0x69e6ae0b64978001353374,27,49),(0x24f1c451d8b2702f267abc,28,29),(0x112c697a24b2d3ca8f04aa8,28,36),(0x11257097a454cc81a0051c4,28,46),(0x6f2128b77e7ec768ee4bdc,29,29),(0xabcc1f270e1150cbcb5bc,29,31),(0x335df41ef46fd8b1ce968,29,39),(0x16c2c91f0c1231bb63f80f4,30,50),(0x2d2052acc3ddf96028ce9f8,31,47),(0x2728d877b8e5f50ff7ee6fc,32,36),(0x2b53489ef811209c0fd2010,32,47),(0x297c66ed8514c36a4fcb208,33,34),(0x592fe94061ca9e7639352,34,38),(0x2ca52ebba68b34dd0f1c70,34,41),(0x5cdb422256ccaae9929e8e,34,43),(0x3ae4f5f583f2ecb320bd28,34,44),(0x4af58208ccd38c0ea522fa,36,38),(0x441065b31ad17b7b14f618,36,41),(0x25fd14e136a91d172a4040,36,43),(0x2b5e1ee66b1df3519ea8e3,37,39),(0x15deec4860658b2100106d,37,43),(0x4171b4f9bcb2411e5c8f7a,37,44),(0x396c36ad6c6af163b97287,38,50),(0x2f8f8433977bc66c94f4a,39,46),(0x13e302f79e7fbcec080382,39,49),(0x22fc390316add536138ce9,39,50),(0x2c69fd5351a5de3a1a2b5c8,40,46),(0x17fc50ba4d22e8538b8f88,43,45),(0x1f6437b4a237923ece3055,43,47),(0x403bd8ba73ecdbec2e5337,43,51),(0xb1a0499b0bf837963903,44,44),(0x4c45c70c1d9f9eb830f15,44,45),(0x6c89e89171e70cfa3f0f9,44,46),(0x9466cb82fd9e219083d703,44,51)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 2
def width : ℕ := 111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t14 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C05.N14

namespace W113Vega13.C05.N16
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t16.length := ⟨by decide +kernel⟩
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3d09595e80b5bb98770,0x1100100111200,[.raw 2 0x17df57f 8 0x12d020b04012a02]⟩,⟨2,0x3e232d2567dc6595350,0x100102111000,[.raw 2 0x37df57f 8 0x12e02012a020c04]⟩,⟨2,0x4b35df35c7a6ee0030,0x1001102111001,[.raw 2 0x1f5f57d 8 0x128020c04013102]⟩,⟨2,0xe1c0d5dc2a6fb63250,0x110012000110,[.raw 2 0x35f7fd7 8 0x131020128020c04]⟩,⟨2,0x17b26e695111cbd50,0x100101211000,[.raw 2 0x37ddd7f 10 0x12e02012a0222020c06]⟩,⟨2,0xf068e2439a9c83ee90,0x110101021001,[.raw 2 0x35ddf7d 21 0x133020d2b0729012602ac230a1a78183c0d02c50f]⟩,⟨2,0x157fbb9343edc885650,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1310222020c06012802]⟩,⟨2,0x113934b6de6d58479d0,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12a0222020c06012e02]⟩,⟨2,0x20901ec093ff177b7c0,0x1000110121100,[.raw 2 0x1fd775f 42 0xa300a2d012c5a2428230219161802170210020f080e4117042c012b01c823501d0a1c280e0a0d01e10f]⟩,⟨2,0x68133d0e6dcdfc0100,0x110101020011,[.raw 2 0x35ddff5 24 0x1933012b01291907062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x16db49a3ac9c7456710,0x2111011000011,[.raw 2 0x3575ff5 6 0x13202012d02]⟩,⟨2,0xa2e4c9cb33578fe920,0x1111012000011,[.raw 2 0x1577ff5 10 0x13202012e012d012a06]⟩]
def pts : List (ProductTerm t16.length) := [(0xf7d0a885ad61cca820,11,43),(0x2bb61553cb335f7e2e,11,44),(0xf7cc025c8a89adac00,12,13),(0x42547f6380a0ef0408,13,44),(0x88f4d9930cf480e0d00,13,50),(0xe9b6f42f8ca490f60,14,43),(0x1a3290c3d9dd67cc000,14,45),(0x3f09c886bd426928ef0,14,47),(0xc50643fd345942910f0,14,50),(0x3ab342d0905895904a,15,44),(0x84f4ea1aabdfb242b0,16,44),(0x4916f6cff7f0977da90,16,45),(0xae5bd21380f37ecf20,18,18),(0x2aeb46ff5ba8c6f2a40,18,24),(0x1be1565cd555db91c60,18,29),(0x393ddc9531b627ee50,18,43),(0x90a221d7fe9d10cb92,18,44),(0x3b562ae75a920690dd0,18,46),(0x3dcc32c7e4c558d7f8,19,44),(0x251521b8f2a1eb9d6e0,20,25),(0xc30c62fa1fe73149560,20,34),(0x137d3d8d5e65627fb80,20,40),(0x155ebb97c6fb9b580320,21,36),(0x48592481c0cd8b78260,21,50),(0x157fcb6a0269d45e0,22,29),(0x1d57c0bd5a0d2dc9400,22,34),(0x1824f85ac6462b240,22,37),(0x12f8336f7b64793d0c0,23,24),(0x3a5a7e44ca84d4a5b60,23,34),(0x1defe0412e7ecb7c720,24,24),(0x71a3b63af36452bbc0,24,43),(0x4a50735e97ac49600,25,25),(0x1bd198a4f3e5f77f70,25,44),(0x13f2a530336339b4b80,25,45),(0x2b9f2945abb6a71c8c0,26,34),(0xea1f046c12f34700240,26,36),(0x24f6150cf6c4256780,27,47),(0x27bbc64ec36e9007480,28,34),(0x50d49a0c229200ae3a0,28,36),(0x191427c75dd36e3a00,28,39),(0x41595393cd4f2e4d180,29,36),(0x1c00da6129ca8eec60,29,39),(0x70c9bf367ebf286400,29,43),(0x5e8fcf5f7f7dfcce560,29,46),(0x5af9ccd342cf2961050,29,50),(0x93796932716962dd1e0,29,51),(0x151ed931491eb438cc0,31,34),(0x576c0dc228f8e18d90,31,45),(0x57e540e700ada77cc80,32,36),(0x102afd861399cb8c3c00,33,34),(0x942bf24a406bed8de0,33,36),(0x9f7712014bba3f2f70,34,39),(0x194d32add8a0caa1c40,34,41),(0x799670ae78101039e0,34,44),(0xc8fa31f757b5dc0a38,35,44),(0x13fa101364f6b4da520,36,38),(0xdc1bc93d7a9431bb00,36,41),(0x2671d634c478119240,36,43),(0x1e54f1beb3e84ecf40,37,39),(0x60f11cfce3a1acc358,37,43),(0x17d17a24ffffabf0,38,39),(0x1011b0e344ac9309f8,38,47),(0x4d2fbf62aeb57c0620,39,40),(0x7ca05bf96b4534a148,39,42),(0x7f61db6fec558926c8,39,46),(0x8a3b121f7f1546220,43,43),(0x12ed9f51535db843d,43,44),(0x1125ccb248d884d9ac0,43,45),(0x15f5ac066d39c6688,43,46),(0x16730fafb92652cfa88,43,50),(0x32da09f495deca598,44,44),(0xa5b00bb3ad70161a1f,44,45),(0xa7010f45be71c18b8,44,48),(0x19da3458744f8292c40,45,46),(0xcc7a12d4aba7259bf90,45,48),(0x9063f597f0fbb7008e0,45,49),(0xdc892b5538fff38cd30,45,50),(0x153dd4fb5bf0e5f87fa0,47,47),(0xb7e806f9942f4d390b0,47,49),(0xa9baad57d818f5692a8,47,51)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 1
def width : ℕ := 97
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t16 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C05.N16

namespace W113Vega13.C05.N17
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17.length := ⟨by decide +kernel⟩
def p : Fin 21 → CachedRows.Data := ![⟨2,0xbbcadacf626eed8065444,0x1100100111200,[.raw 2 0x17df57f 8 0x12d020b04012a02]⟩,⟨2,0x3ed8183a87c85926102,0x1001102111001,[.raw 2 0x1f5f57d 8 0x128020c04013102]⟩,⟨2,0x27324bd23c00cd2416224,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12d020904013002]⟩,⟨2,0x1a51aa94e447b6bf9d90c,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12a020c04012e02]⟩,⟨2,0xcca229e5f28099e5ab682,0x100102111000,[.raw 2 0x37df57f 8 0x12e02012a020c04]⟩,⟨2,0x8e7d0a855e003af654512,0x1001010100120,[.raw 2 0x1f777df 34 0x1330203a93203a92e132c0329012706d22401c8210a1f01aa1d01b4160a12079d17]⟩,⟨2,0x2de4e1cc795a953d7df84,0x1011010200110,[.raw 2 0x1d77fd7 10 0x133020a04012e020004]⟩,⟨2,0x8993b965939bb0029b2f8,0x110012000110,[.raw 2 0x35f7fd7 8 0x131020128020c04]⟩,⟨2,0x12d058ffb9a8e087c823e,0x1110012000110,[.raw 2 0x15f7fd7 8 0x131020c04012802]⟩,⟨2,0x79454519bba679907df9e,0x110101011021,[.raw 2 0x35ddd7d 34 0x3a93203a92e132c0329012706d22401c8210a1f01aa1d01b4160a12079d17013302]⟩,⟨2,0x1fefd1ed61f628d2ffa10,0x100101211001,[.raw 2 0x37ddd7d 10 0x12e0200040133020a04]⟩,⟨2,0x9558e13e452f61fb73070,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12d02013202]⟩,⟨2,0x128c0d45ba197b703b776,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1310222020c06012802]⟩,⟨2,0x4ccd35a18d525abfc0bee,0x1000110121100,[.raw 2 0x1fd775f 40 0x64336430642d042c012b01c82428183217320f02c513042c012b01c823501d0a1c280e0a0d01e10f]⟩,⟨2,0xcd9b76ee60f3d83a7914,0x1102111001,[.raw 2 0x3f5f57d 8 0x128020131020c04]⟩,⟨2,0x2400d3ca686d34325066e,0x2111011000011,[.raw 2 0x3575ff5 6 0x13202012d02]⟩,⟨2,0x199034b29fa2ca4f96388,0x1111012000011,[.raw 2 0x1577ff5 10 0x13202012e012d012a06]⟩,⟨2,0x42d7e81fe14bbfb8c7e9e,0x1101211001,[.raw 2 0x3f5dd7d 10 0x1280201310222020c06]⟩,⟨2,0x41c57c529dac435f0872e,0x111001020011,[.raw 2 0x357dff5 40 0x42c012b01c823501d0a1c280e0a0d01e10f64336430642d042c012b01c82428183217320f02c513]⟩,⟨2,0x559f25c6d3af5135c84fc,0x1000110101120,[.raw 2 0x1fd775f 43 0x2ac33082c012b042704d824281f0a17281628120a1002c515042c012b01c823501d0a1c280e0a0d01e10f]⟩,⟨2,0x1985a4a95a1e592817f7a,0x111011200011,[.raw 2 0x3575ff5 12 0x132012e012a022208012d02]⟩]
def pts : List (ProductTerm t17.length) := [(0x642450bd7e2a1e5e6ad36,0,41),(0x1619600ed02ed8821e6494,11,14),(0x5c251aa332d143fc8b780,11,18),(0x323a0e8934dbcedb9ade4,12,41),(0x2eed4bede2a8d4e020c10,12,43),(0x25d44ec743baba38caa2a,13,44),(0xb6bb8a1f3e1cf52bba74c,13,50),(0x1f744625ee03adcbbecd18,14,14),(0x341c50b297d1b47a1adb0,14,18),(0x30aef0a0a793495758e48,14,44),(0x688fb4facbf1311b43b0,15,18),(0x130cbabea7cd5052fd33a,15,44),(0x135d4c5eda1ebf1107e8ee,15,47),(0x1e3abe79663a35e056698,16,44),(0x893b955312de0821ac1a8,18,18),(0x93b51c28073bd00db254,18,28),(0x4f84ee20d84b678d23af4,18,29),(0x8a8f6629687666910ab10,18,32),(0xb84f2de470ff3b1704e2,18,43),(0x39ad28515ab335b979236,18,44),(0x7cd20331928ca355109f0,20,34),(0x1784ff203e9679ec117f3c,20,51),(0x4b08e92618a4bc59aa6a0,21,36),(0x1ab87d15c16a96eac04f0a,21,37),(0x8a42de6bce39643363d24,22,37),(0x465f6c4969b0d8b3e644,22,41),(0x1161fab1be4f135b068ce,22,44),(0xdc4d4d6e0772cc5cf590,23,23),(0x20115a92cae40aac5ed10,23,34),(0xe330d5321903940d7d30,23,37),(0x62bb9e3e9b564c243b616,23,40),(0xee27cb4ff9812e44caf2,24,44),(0x22fd52013cd4c8c297d528,24,46),(0xddc813f35a3051723dc7e,24,51),(0x7582e281b3684d9ba619c,25,45),(0x3005f3ddb7d17f11a55c28,26,34),(0x407033af0eb929a344c564,26,36),(0x2c41d2f49f1de48cb550,26,44),(0x4acb79aaa06c85c993f4e,27,47),(0x2d52f297356a4e524823e0,28,36),(0x9985d8739c311f179708,28,39),(0x2cebb88ca4fb3a607362,28,44),(0x132f817d6385e95b9a3f2,28,47),(0xb6aa20b01e3f887d43edc,29,29),(0x1c4028326aa2e6c8f1e8c,29,31),(0x1345b168b928ba7c4dfae,29,39),(0x2016c23d541ced6af10,29,43),(0x20b8c180b4db8760c8cba,29,44),(0x1f2a48d5412e15a815435e,29,46),(0x345b49ef3781ffcfe27a6,30,45),(0x1f33c258bbfb030b6ca074,31,47),(0x1105fca811eb92c2fc3af6,32,47),(0xfd1b7d01d2271d720dcd4,33,34),(0x401bcd49aed23f6ca1c904,33,36),(0x2ce7af235d521ec608a18,34,38),(0x3e98b86d1ffff76ac8478,34,39),(0x148f7fa6cabaab3b737a4,34,44),(0xf890861841906ee62606c,36,38),(0x5e3f28988df0e212e3572,36,43),(0x92a1ef065637f2f53ed5,38,46),(0x1cf4504d056ed412d436a,38,50),(0x234ade0a925d91e42cb75,38,51),(0x89d515071659727f01d,39,39),(0x2950b64f1c10cea8957c,39,44),(0x68898f05cdb5a7e7fd86,39,46),(0x3cd04913328e90088b606,41,50),(0xd15aef43d25750e760b,43,43),(0x4fdc70fee5392d0db0f69,43,50),(0xed8fcacf2d30afd94462,43,51),(0x27c4c9fb4c54050019e8,44,44),(0x1b71b1fd48ab31b10b8ceb,45,48)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 2
def width : ℕ := 107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t17 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C05.N17

namespace W113Vega13.C05.N18
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18.length := ⟨by decide +kernel⟩
def p : Fin 12 → CachedRows.Data := ![⟨2,0x8cc7e49a5c1da9f90,0x1001100111200,[.raw 2 0x1f5f57f 11 0x1931012b01261907013002]⟩,⟨2,0x1bc63ebf28cb7cbdabdc,0x1100100111200,[.raw 2 0x17df57f 8 0x12d020b04012a02]⟩,⟨2,0xc1893a5cb116b2b6efc,0x1000100111200,[.raw 2 0x1fdf57f 31 0x12d021930192c012b012609e2230a1e141c04881b141a028e0e0a0d0ac617]⟩,⟨2,0xb6de9f70b5083915558,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13102013002]⟩,⟨2,0x1e9c699ff8806fe71970,0x100102111000,[.raw 2 0x37df57f 8 0x12e02012a020c04]⟩,⟨2,0x648bee15b8bbec18650,0x100101211000,[.raw 2 0x37ddd7f 10 0x12e02012a0222020c06]⟩,⟨2,0x17f6ce2f522e7bc049c,0x1001100211001,[.raw 2 0x1f5fd7d 35 0x13102048d307d2e132c1a2b7d2a058a2501fa2404d82302de221420141e141905bc19]⟩,⟨2,0x1057f0998b2c42c80078,0x1000110121100,[.raw 2 0x1fd775f 42 0xa300a2d012c5a2428230219161802170210020f080e4117042c012b01c823501d0a1c280e0a0d01e10f]⟩,⟨2,0x5b97746180eba641718,0x110011000211,[.raw 2 0x35f5ff5 11 0x130021931012b01261907]⟩,⟨2,0x4df2d327c1b3aadd198,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12a0222020c06012e02]⟩,⟨2,0x630e1e4e4bc8408bd8,0x111011000211,[.raw 2 0x3575ff5 31 0x1930192c012b012609e2230a1e141c04881b141a028e0e0a0d0ac617012d02]⟩,⟨2,0x7d38a028e7c7b2102d0,0x111011020011,[.raw 2 0x3575ff5 31 0x1930342c012b1b29012609e2230a1e141c04881b141a02980d0ac617012d02]⟩]
def pts : List (ProductTerm t18.length) := [(0x1d1fd20e7bd929395bc,11,44),(0x676b5aa30352b4366ca0,12,13),(0x32f6e70aff211ad3f828,12,14),(0xbebd4f17d4b947eea30,12,38),(0xa67b23a5c97a8cc1460,12,43),(0x38ced6c564ce27350ea,13,44),(0x195597cb9dd82fdb6100,14,14),(0x542d7a398f1dc272bb0,16,16),(0x767f0b8b5ebe3544a0,16,43),(0x8794959243369333e7c,16,44),(0xcff236243a49556e35c,16,46),(0x29469a46f3ba09d9726,17,44),(0x37c79c633642df2cb788,17,46),(0x13bd2dbf51f2bee38f8,18,43),(0x24a408ef6f08488384e,18,44),(0x9dc67b582b063048000,19,29),(0x9fcac343b6bbaa8564,19,44),(0x48c4693440e15346b70,20,25),(0x30bba7a4db8f94b3dfe8,20,34),(0x5170ffc266936f773f88,20,35),(0x229bf6d0212a6beed0b8,21,36),(0x23645c3c40a708e02f94,21,37),(0x1245280fc5631b680ec,21,43),(0xfb48cd32400d3e6c8e8,21,45),(0x30a9b909b4afcfc5a50,22,41),(0x3e99df9adfe4ca578,22,43),(0x206ebfbb4f03858fcaf0,23,34),(0x42a5ad4b6fd329ff30,23,43),(0xdd008e2f3b320c58998,24,24),(0x5f3b97bfcefe3e42740,24,25),(0x4b83f571d2ae2392c0e0,24,34),(0x26495e221e0f078f4c,24,39),(0xb79f4ee5834e6e798d0,24,47),(0x12e45b4f55590046960,25,25),(0x7739dab6505c0ed4c5e0,26,36),(0x382b5548e3f8317e9a8c,26,49),(0x24560289982dc70c3e4,27,39),(0x2dc4683fe111f913e724,27,46),(0x592aa876bcb8786f7ff8,27,47),(0x5124e69edfa32ea7e598,28,36),(0xfc2ec0ae2bf314a2f8,28,39),(0x176ef9d3628871a1108,28,44),(0x94eb7506acea2e8d830,28,46),(0x3fbcb19a76d417d233f4,28,49),(0xbbdd91f305ff0e1e6b8,29,29),(0x8928675638e2fce2a4,29,39),(0x1391cde4b3be6649068,29,41),(0x67078f6c7ba5ae20438,30,34),(0x533358d2aeb85eaec5c8,30,36),(0xd7088187d46dce7464,30,44),(0x32258cea3819452562b8,30,49),(0x16c8b6e62edabd8460,31,43),(0x2edf019d517987868108,32,36),(0xda97c7d998b63bc7828,32,45),(0x5955468c4c146350db70,33,34),(0x1b089888ba7cdad830,33,43),(0x1336f0fcffaaa0376b8,34,38),(0x6d6c603970cd12df110,34,39),(0x56e814b28f23aa79794,35,39),(0x852818acceeb42167a0,35,41),(0x875cce49a061ff790a6,35,44),(0x65658403bb868dc08d8,36,38),(0x8b1f161fef7a18c3ebc,36,41),(0x18288dadbc14a2c896c,37,39),(0x4b916d3d5564011a58,37,43),(0x74823f9a12b4df130,38,39),(0x1a9aae4dbbbfab0e920,38,46),(0x28f1d1ac60cd0547ce0,38,49),(0x3b957b001c03077103a,39,42),(0x3516c1ff496412bbb0,39,43),(0xbcb3180a3a5504bb,39,44),(0x329eda287e755a060aa,39,46),(0x598b3e019a3392026a0,41,46),(0x1728b5cee4b11f52d18,41,49),(0xc7162b185537cf37a,43,44),(0x2ef0e0f050f3e9056e4,43,45),(0x21499b8a1b047c91e5c,43,49),(0x170b8d684c557c20df,44,44),(0x47f692db60e07d750e2,44,46),(0x477840a98602e35a08,47,47)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 1
def width : ℕ := 99
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t18 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C05.N18

namespace W113Vega13.C05.N19
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t19.length := ⟨by decide +kernel⟩
def p : Fin 10 → CachedRows.Data := ![⟨2,0x14608ae2366ad1989a0,0x1100102111000,[.raw 2 0x17df57f 8 0x12e020c04012a02]⟩,⟨2,0x28c5c07e04872315168,0x1100100111200,[.raw 2 0x17df57f 8 0x12d020b04012a02]⟩,⟨2,0x100aeb9b8c77a28cd78,0x100102111000,[.raw 2 0x37df57f 25 0x12e02282f052d022c2d2a5a24021d021704151214280e6415]⟩,⟨2,0x17cbb0cc5a4c704570,0x1000110121100,[.raw 2 0x1fd775f 23 0x12d020704042c012b01c823501d0a1c280e0a0d01e10f]⟩,⟨2,0x9d6894c5ddc0195970,0x1101001210001,[.raw 2 0x177ddfd 17 0x12f020b04012c192a012732243222190b]⟩,⟨2,0x1144248f16f61672ac0,0x111001020011,[.raw 2 0x357dff5 23 0x42c012b01c823501d0a1c280e0a0d01e10f012d020704]⟩,⟨2,0x3bfa0f7014e24eff50,0x110112000111,[.raw 2 0x35d7fd5 33 0x192f042c012b03f42401fa23141f6e1b0a0f280e0a0d02ac15192f012c01271907]⟩,⟨2,0x2b9b361b78150f40b0,0x111012000111,[.raw 2 0x3577fd5 32 0x52c01fa230220021e021c681b041a360e020d028913192f012c012732241909]⟩,⟨2,0xe2bf0a6ff397afb520,0x1011012000111,[.raw 2 0x1d77fd5 25 0x282f052d022c2d2a5a24021d021704151214280e6415012e02]⟩,⟨2,0x1181ae6687a602254e0,0x110110201110,[.raw 2 0x35d7f57 30 0x1e2c012b01290baa2202b61e141c02b61b141a02c0100a0f0c8e15012f02]⟩]
def pts : List (ProductTerm t19.length) := [(0x71cd01f6fe141ebcf8,0,18),(0x1bb062faf2c3e5e518,10,39),(0xd08e669151c6b0a7470,11,11),(0x6d02f6e5b9d3ae18230,11,27),(0x3b1fcfbe2d4ec54bf8,11,44),(0x1e1ccb53cb4fac0a9080,11,45),(0x333d46058db512de010,12,25),(0x27d7883d506cd301c70,12,35),(0xca35767a4b91c172670,12,42),(0x89295a6cb52fa74de8,12,43),(0x15aafd0caf188dc0d9a0,12,47),(0x5e74de25e04533cfe9c,13,34),(0x651bc81c31f41c17e60,13,36),(0x41c504ecedcd270e9e,13,44),(0x50e9e028b81843a060c,14,14),(0x289b74a67371ec82f40,14,16),(0x3035b160e47ad9da38,14,27),(0x1df9d7ec9eb64547f38,14,29),(0x7c7fd8cd2bd7c118724,14,36),(0xa634073186dcd97774,14,44),(0x72f968bb4e25e4b6984,15,36),(0x429ac82c992f111d78,15,44),(0x471b06285c03ec3930,16,16),(0x1a0967e99350bdda5c8,16,29),(0x4cd4406221dfe24647c,16,34),(0x82da775bc5d466022c,16,44),(0x2bb030326cfc57b24b8,17,36),(0xb92e9bd22efdf4ba,17,44),(0x3e5372c0d05c8f53d0,18,18),(0x6472d3260c5dd74080,18,23),(0x92d6ca479d002e1b70,18,31),(0x7879d76012013739ac,18,37),(0xe1b8b5a57c51eef2b4,18,40),(0x77f72c887c4a6e6442,18,44),(0x345622bb747d272658,18,46),(0x3bc2eb09c2f312ebd0,20,22),(0x7d8f87ef8f754d10a0,20,25),(0x394fbcc96846d594b40,20,34),(0x5fcc368bb9f18dbaf0,20,42),(0x18b46b71c8c261aed8,20,43),(0x144e3c66c7131d35280,20,47),(0xc9786f4c632f4e4590,21,34),(0x2dbcc6b20dda65ab0a8,22,34),(0xce0a2476ad1506cfe90,22,36),(0x4420169375e01950a64,22,37),(0x258ac35bad21067adc0,23,34),(0x3ec7c3f7c7baa68850,23,47),(0xe15f69dbb30cb2aa98,24,24),(0x1432a913e6129cdb4,24,43),(0x225040135bd25e80000,24,47),(0xb8f69ce845fa1389c,26,44),(0x201b92d33f987aa6b3c,27,27),(0x725fdebba59927b4,27,39),(0xb71090319d48d3d5a,27,44),(0x4c1154beed51bbffa8,28,44),(0x176bc899fe04efc35c8,29,29),(0xf9cff2ea39a020cbb0,29,31),(0x259682efd64e36746b0,29,35),(0x592d2262118677f18,29,39),(0x1432a913e6129cdb4,29,43),(0x64818df44f20a4713f0,29,46),(0xd1c5f50ecc805ce16,30,44),(0x9e7c1743dc60ca4dbc,31,37),(0x89d8aee0e8d9192a8,31,39),(0xc2e6c99c36fd4821458,32,36),(0x248ac4e5a226fb0f3c,32,39),(0xb503e328b4e96a501b8,33,34),(0x73e461392d707a8362,34,39),(0xfa571e0777da64d06,34,41),(0x26699933c058bda202,36,38),(0x1840ead1aaf00e35c,36,43),(0x46fff081587aba95484,36,47),(0x5f059fb979eeefb228,37,46),(0x16874598d83465ad3,39,39),(0x8249ecde1f996f1a0,43,44),(0x34277b5beea6c75d4,44,44),(0x5fbd31c0b5d3dbbc029,47,47)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 1
def width : ℕ := 97
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t19 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C05.N19

namespace W113Vega13.C05.N22
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t22.length := ⟨by decide +kernel⟩
def p : Fin 12 → CachedRows.Data := ![⟨2,0x60ae57dbf1244148,0x1100102111000,[.raw 2 0x17df57f 8 0x12e020c04012a02]⟩,⟨2,0x7b8f1e32a0297466,0x100102111000,[.raw 2 0x37df57f 8 0x12e02012a020c04]⟩,⟨2,0x65cbef56d0d80ad4,0x1110010002110,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x687c00b3b9be8f14,0x111001020011,[.raw 2 0x357dff5 39 0x42c012b01c823501d0a1c280e0a0d01e10f042c012b03902401c82350180a170a0f280e01e111]⟩,⟨2,0x380763064e586abe,0x100101211000,[.raw 2 0x37ddd7f 10 0x12e02012a0222020c06]⟩,⟨2,0x46fd126df1dcb18e,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12a0222020c06012e02]⟩,⟨2,0x7189c5f720f34f5c,0x1000120111100,[.raw 2 0x1fdf55f 24 0x42c012b03902401c82350180a170a0f280e01e111012d02]⟩,⟨2,0x35e19cf9168d6756,0x111021000011,[.raw 2 0x357dff5 24 0x12d02042c012b03902401c82350180a170a0f280e01e111]⟩,⟨2,0x18873f5bbe781d44,0x1000110121100,[.raw 2 0x1fd775f 39 0x42c012b03902401c82350180a170a0f280e01e111042c012b01c823501d0a1c280e0a0d01e10f]⟩,⟨2,0xdae02c37610fe80,0x110010002110,[.raw 2 0x35f7fd7 8 0x12f020128020c04]⟩,⟨2,0xc76fae7ae675232,0x11010200111,[.raw 2 0x3d77fd5 10 0x12a022204012e020c04]⟩,⟨2,0x7f3494c3234b490,0x1101112001,[.raw 2 0x3f5d5fd 8 0x12802012f020c04]⟩]
def pts : List (ProductTerm t22.length) := [(0x7fc42be86ece8bfc,0,20),(0x14fb53c6ea34042b0,0,22),(0x9cd33e438fb6d984,10,25),(0x411a81a13bc81f4,10,41),(0x1a9023086a2d236,11,39),(0x26a8189a7f42f62,11,43),(0x188ac79bfbd65ce80,12,19),(0x1a892aadba5d14df0,12,25),(0x2abe5930f9efe69e,12,41),(0x86962c17c4bae3e6,12,43),(0x2222f7f206a6262b,12,44),(0x385e1e81767c2db8,13,22),(0xa238feaf9a58d67,13,44),(0x7ab08044b30c4844,14,14),(0x8d922cc7cf8320b4,14,20),(0xd410057f9cb3a00,14,31),(0x1f5d4bf4081e69b3,14,44),(0x1941c12fd3e96f00,15,18),(0x24b673c613af3b38,15,22),(0x45f3b676b6adda000,15,36),(0x5e02a56b1f1c206,15,40),(0x67613c142bcb5db,15,44),(0x72bc8f210cfcee0,16,43),(0xae7b51c1d034b67,16,44),(0x1775cb98f9bc98ec,17,36),(0x88c4f0f0e893069e,17,46),(0xc6b951624a3e091c,18,18),(0x3fe0814340d0a564,18,37),(0x5e4239133821c30,18,43),(0x1324e7c92c58fda3,18,44),(0x32798360b06a6446,18,46),(0x199442ef613f08be4,18,47),(0x25089733f57b0,19,29),(0x15d63bccfcf7170,19,43),(0xe64b637e7998f73c,20,34),(0x4488c14fbc48fab8,21,29),(0x2e53683d358f89828,22,34),(0xf8e0df0fdf60a740,22,36),(0x2da742f5503253e,22,41),(0x3f09231c4449ddd,22,44),(0x6c73bbcd2eea72ec,23,24),(0x4e78e8ffd4cb1810,24,24),(0x180b85b28fce33112,24,40),(0x149c33949de5465e,24,43),(0x2fd10d11335e6c88,25,29),(0x2b1347bc75e0c9dcc,26,36),(0x5a272a0b22fa57d4,27,36),(0x76c7fd47138faf0c,28,29),(0x2158ee93fc92e7104,28,34),(0x44668ac6d300d8b88,28,36),(0x180ab84daac694a4,28,47),(0xba3cd49dfcd7364,29,30),(0x72b9ed02d9e426e0,29,31),(0xdc8d07c2aa0f990,29,33),(0x15876776f0fcd30,29,41),(0x18f9e279092b6160,29,43),(0x877e0fe2f05b6f1,29,44),(0xfb631c6fcf66d482,29,45),(0x99e5c518845e8b70,31,47),(0x11b78d7a31d6f054,32,32),(0xca3c4b3a71d22,32,39),(0x5526d743e21b683,32,44),(0x2deb01625925b720,33,36),(0x3ce5a84b26c1e288,34,39),(0x2177ad776c8066b2,34,41),(0x25c84b37798eea88,34,43),(0xb337967b30522420,34,44),(0x1cb48f1668db6774,36,38),(0x2a22425877fee33c,36,43),(0xe67714baf9e730c,37,44),(0x3eb666998b4a94a,38,40),(0x7fba2d684f30498,38,46),(0xe545fa5e9e3b38,39,44),(0x14218afdbaacad00,39,46),(0x12e134b4a4fa8bbb,39,47),(0x2d5b03c82dab5d,41,43),(0x21649d0ad82620fe,42,42),(0x2471f30b1eeba5de,43,47),(0x2bf19a81035a8fa,44,44),(0x50ace10658491519,47,47)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 2
def width : ℕ := 87
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t22 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C05.N22

namespace W113Vega13.C05.N25
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t25.length := ⟨by decide +kernel⟩
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1eb1267f2c1e931edaf4,0x1100100111200,[.raw 2 0x17df57f 8 0x130020c04012a02]⟩,⟨2,0x307a822728cb81b0ef4,0x100100111200,[.raw 2 0x37df57f 8 0x13002012a020c04]⟩,⟨2,0x67d4f97d3bb38f11814,0x200100111100,[.raw 2 0x3fdf55f 8 0x13002012d020c04]⟩,⟨2,0x2d834d5295eab5fa0024,0x100102111000,[.raw 2 0x37df57f 8 0x12e02012a020c04]⟩,⟨2,0xa3e6add5d4b89f3c5d8,0x1001102111001,[.raw 2 0x1f5f57d 23 0x3a92f0b2c06270a21321f0a173c163c1203c211013102]⟩,⟨2,0x24fb05889d0f8de1f68,0x100101211000,[.raw 2 0x37ddd7f 10 0x12e02012a0222020c06]⟩,⟨2,0x10e008c50ee364034390,0x110012000111,[.raw 2 0x35f7fd5 13 0x131020004192f012c01271907]⟩,⟨2,0x42fb28a6d388da961c4,0x1001101210001,[.raw 2 0x1f5ddfd 25 0x12f02283119300f2e192d012c0a232822021e10160a104615]⟩,⟨2,0xdf03ed568d7e548ac14,0x1000120111100,[.raw 2 0x1fdf55f 24 0x42c012b03902401c82350180a170a0f280e01e111012d02]⟩,⟨2,0x1722ae25d722b78a76cc,0x111001020011,[.raw 2 0x357dff5 39 0x42c012b01c823501d0a1c280e0a0d01e10f042c012b03902401c82350180a170a0f280e01e111]⟩,⟨2,0x69cc57d5cb69aeeaf28,0x111021000011,[.raw 2 0x357dff5 24 0x12d02042c012b03902401c82350180a170a0f280e01e111]⟩,⟨2,0x55013842f24f684f83c,0x1000110121100,[.raw 2 0x1fd775f 39 0x42c012b03902401c82350180a170a0f280e01e111042c012b01c823501d0a1c280e0a0d01e10f]⟩,⟨2,0x1c4d80d126710579c414,0x110010201110,[.raw 2 0x35f7f57 25 0x283119300f2e192d012c0a232822021e10160a104615012f02]⟩,⟨2,0xe02cffbf9c0ba1e9be0,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12a0222020c06012e02]⟩]
def pts : List (ProductTerm t25.length) := [(0x6ed2e7ae0cb466d165d8,10,16),(0x2b94caf1d40fba3fc44,12,41),(0xac25ae648cd50c18eb8,12,43),(0x5901fd73bb043f71ea6,13,44),(0x5ffee89da809d4f7a060,14,14),(0x38b22542308283d08d28,14,16),(0x1d0be4a6b8776a05d9c8,14,29),(0x939fead576bdd044c48,14,31),(0x9bc2af5cc6573d6dcc,14,43),(0x81acd6b8e7f18f22e6c,14,44),(0x7808b254ce004ece58c,14,48),(0x3756841b7badb21dd248,15,34),(0x585aae1bb0077c908d18,15,36),(0x333d62dd899ed08c722,15,44),(0xe2dd729f35222db0ca0,16,22),(0x2acdb7f575d97ec74f98,16,29),(0x12fd12abf324e928ae4,16,43),(0x963eceb5754ffcc4822,16,44),(0x335fb1325985a6ad7720,16,48),(0x9f2eef2a7c5dad72b68,18,18),(0x2632c2ea4ea96eb130c,18,37),(0xd4eb171e7101b67b5ec,18,40),(0x828e4eb20fb5fb6a298,18,44),(0x2bf42d6ea0219e64610,18,46),(0xbfe90a392cbb7f937d4,18,47),(0x1904553fad32358d2ba8,19,34),(0xa963ae71e2775ef4340,20,22),(0xcc9419e7198e6b7a150,20,25),(0x15123f780957888a0dc8,20,34),(0x710c58cd57e27eba2e10,20,35),(0x6ae8bb78609f57a8643c,20,45),(0x30667956b1f02c7ee908,22,34),(0xa769e3fb764417de2458,22,36),(0x225a503ac0e8d7b62654,22,37),(0x10585492b6616438c540,23,24),(0x127334d363bb2f056d20,24,24),(0x18d8ad2eb13fea1a79b4,24,40),(0x3483ef9bcb4929dec98,24,43),(0x49a964d4dd351f949540,26,34),(0x761c24d6ff3d5efa7660,26,36),(0x11422c41dc154ea2ffc,26,44),(0x1123db8621e7358f3160,27,31),(0x38f4b5071661649f98c0,27,36),(0x16b7e148ecbf5b53802c,28,37),(0xdc66c2ad093133fe30,28,39),(0x64752089689f2ad9318,28,44),(0x16b7e148ecbf5b53802c,28,45),(0x130c28b61e191b04d80,29,31),(0x1619f9edf272c8e0abb0,29,33),(0x29f60a2f4cbe8d16188,29,35),(0x430e196410e25a143a4,29,43),(0x44976e126d0d55a64ca4,29,45),(0x2940f0aca9c79d022158,29,46),(0x1895bf550089c5858b0,29,49),(0x6eba61174b585af964e8,30,36),(0x21bc8a7ae93ac62553c8,31,36),(0x1ce93a5115799d4bd058,31,48),(0x9c242babcd089ac460,32,39),(0xf9d4d89893c6d6a73c,32,44),(0xb774f47791aee3112558,33,34),(0x3b4fa8e512dce4134380,33,36),(0x5006611978437ef450,33,44),(0x4ce74e64c45bfc5cd88,33,45),(0x133668b34f2ecf93eec,34,41),(0x2c1aa776e0fe56d81ae,35,44),(0x1a777e74d8b4eda1bfbc,36,38),(0x600c90b41ec4ab7f040,36,41),(0x24596874adfef88599e,37,43),(0xa2e0d328fb145f9ec5c,37,47),(0x28a32d995c52ca3c4c,39,39),(0x18aadd37c1eb21c77e,39,43),(0x18d7dacadd8850942ea,39,47),(0xe5fe98c19ecc63801a2,39,48),(0x71322982de5809aa6b,43,44),(0x13b20d034198305221,44,44),(0x469eea88e94d059a846,44,48),(0x8bb1ca626cd3ac212620,47,47),(0x44cfd7760e8cc3bf4242,48,48)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 1
def width : ℕ := 100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t25 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C05.N25

namespace W113Vega13.C05.N26
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t26.length := ⟨by decide +kernel⟩
def p : Fin 15 → CachedRows.Data := ![⟨2,0xcc3d96e91c01b4815d04c,0x100100111200,[.raw 2 0x37df57f 8 0x13002012a020c04]⟩,⟨2,0x1503e2d9038a713c4d6c36,0x1100100111200,[.raw 2 0x17df57f 8 0x130020c04012a02]⟩,⟨2,0x3ca97a190e2cec0e189c9c,0x100102111000,[.raw 2 0x37df57f 8 0x12e02012a020c04]⟩,⟨2,0x1959d68b006445037eb748,0x100101211000,[.raw 2 0x37ddd7f 10 0x12e02012a0222020c06]⟩,⟨2,0xec4412d1ec4a91b634370,0x111021000011,[.raw 2 0x357dff5 24 0x12d02042c012b03902401c82350180a170a0f280e01e111]⟩,⟨2,0x1666071fa3d753ed68e156,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12d020c04013002]⟩,⟨2,0x41d70ae6000dbc351bdcfe,0x1000120111100,[.raw 2 0x1fdf55f 24 0x42c012b03902401c82350180a170a0f280e01e111012d02]⟩,⟨2,0x13e389f53fa6a68ed33c5e,0x1002100111001,[.raw 2 0x1fdf57d 11 0x13102192d012b01261907]⟩,⟨2,0x1f3f51c76cff3de0d7260,0x1000110121100,[.raw 2 0x1fd775f 39 0x42c012b03902401c82350180a170a0f280e01e111042c012b01c823501d0a1c280e0a0d01e10f]⟩,⟨2,0xd3c2f30aea2d646088a56,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12a0222020c06012e02]⟩,⟨2,0xdb791dad67704958f76e0,0x1001200111001,[.raw 2 0x1f7f57d 13 0x13102192d012b012632241909]⟩,⟨2,0xfb67df9230f58844c0f58,0x111001020011,[.raw 2 0x357dff5 39 0x42c012b01c823501d0a1c280e0a0d01e10f042c012b03902401c82350180a170a0f280e01e111]⟩,⟨2,0xb35e893683dd4507be616,0x110101020011,[.raw 2 0x35ddff5 32 0x12c78243c230221181d0a0e020d410f062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x15d211b8487dd1e7c0cd4,0x1001101120001,[.raw 2 0x1f5d7fd 30 0x12f0208b32d332c312b281e281c281b281a141003ea0f140e3c0d09fb17]⟩,⟨2,0xd918f308d49e6c0de0440,0x110010021110,[.raw 2 0x35f7f57 30 0x8b32d332c312b281e281c281b281a141003ea0f140e3c0d09fb17012f02]⟩]
def pts : List (ProductTerm t26.length) := [(0x21497137eeaf8e5283b930,10,21),(0x16743a713bec5d96a911f2,12,41),(0x6e960ae16309544b1dc52,13,44),(0x8fbdea0b68885c7e53811c,14,14),(0x4b4557cbf678acfd73be0,14,39),(0xbe2e8b83f78ff75d65418,14,44),(0x35f2df368e1798ccd421c,15,16),(0x1071791beb3594337d93e,15,43),(0x1ddad694fdc747e27992a0,16,16),(0x1e3ee94a9095652f8e74c,16,43),(0x8ae46f46d43c6aa399220,16,44),(0x2effb5f0252bf65b374908,18,18),(0x173b0520f24ae9ba56aba4,18,29),(0x928f3d99ae0729ce1a44,18,43),(0x74d8b5cdb8c6bdf294ba0,18,44),(0x1bbf59fa151e4c0cb67f0,19,43),(0x213043090a565c4dd94de,19,44),(0x17840baf3c58bd5a89aec4,20,22),(0x34b2d4afc157f34aa3fc9c,20,34),(0xc028c68db6f0e18d694c,20,43),(0x6b0e6391d89bc04d0a8480,21,34),(0xb4106408189603a09fa23a,21,37),(0x1618068f7215166258e3a,21,43),(0x3b13b31828b006df57a32c,23,34),(0x21bc2f5366dc36147e93a,23,43),(0x49be86deccf6f21c0b14a,23,46),(0x37e343e3f503fd14fdcfe4,23,49),(0x24ffbbb3591793c08b1408,24,24),(0x543341700b69a558e74c2,24,45),(0x345b836c16708a21f21b4,25,39),(0x2a9afa360f824cd119a0a0,26,34),(0xedcbf28e4e0e21aa0e4648,26,36),(0x75558e0cf83443c456ae6,26,44),(0x4f43df4060e7a95fc21920,26,49),(0x31e79e429d4299ec1c1b68,27,36),(0x12ee5e6095d6b0cc19310c,27,45),(0x1a375476aa4a2f6bb4455a,27,46),(0x9a1735288fb68ed8786e5c,28,36),(0xe8043ed106e8e21b67ae,28,44),(0x100d5cf7f43951636a2f12,28,46),(0x23b3cc6f375a00c0603a00,29,30),(0x2eef5141cfcea65110288,29,31),(0x2aefce18146a68022de80,29,32),(0xba6ed5e6521885a4689c8,29,33),(0x2fb369342969949f096748,30,34),(0x7a601c484873b70853f4fc,30,36),(0x12ae021704b2403a7c780,30,44),(0x2509a06ae2a83a6128b2c4,31,34),(0x66b115ec4ba7ecab6534c,32,32),(0x73a4dd850bf83b020f34,32,39),(0x1592c975cb131c50c30a0,32,43),(0x90382fea6a3983376c520,32,44),(0x10ea7b66babc4e58ba1277c,33,34),(0x110fee11dcc825ccfe22270,33,36),(0x24fe654279c2204ca12b6,33,43),(0x1af96f9b470bcc666a10e,34,41),(0x95df0fe31bc70a3de5e6a,35,41),(0x7d6053ff34fb25d6ee536,35,44),(0x39fa00f9c84576eba75f5a,36,38),(0x2d1b62e0e8a827c42b2ba,36,41),(0x3e59571c4e346d613f97,38,39),(0x270adef89dcf11a653fd8,38,45),(0x1280eb904a28676e4c4913,38,46),(0x11d8b9b4ea9b9115194021,38,49),(0x761d306922ce2f367615f,39,42),(0x72a1ce26896c40a203b4,39,43),(0x6fca2403847b24d39ad8,39,44),(0x12d60bd82d60fedb8ad16e,39,45),(0x90008bfb2f6f47bf8908b,39,46),(0x2b95bc7ecfecd36fa0a2c,39,47),(0x169aa8b72fc143f7b5010c,39,48),(0x49f1ecd2d79abb22b1cf,41,41),(0xf6d270c851e856e186d,41,43),(0x76f92771edfac63c9826,41,44),(0xa5fc2d48c036db83ab45a,41,49),(0x1387aad79ffe5659f3214d,43,47),(0x202c581e6b535418434e8,44,48)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 2
def width : ℕ := 109
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t26 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C05.N26

namespace W113Vega13.C05.N27
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t27.length := ⟨by decide +kernel⟩
def p : Fin 9 → CachedRows.Data := ![⟨2,0x12ee41810022182,0x111021000011,[.raw 2 0x357dff5 24 0x12d02042c012b03902401c82350180a170a0f280e01e111]⟩,⟨2,0x9db54a43c01f4e,0x1011012000111,[.raw 2 0x1d77fd5 30 0x7d304b2f022c032b322a322414200a1f141814160a0f3c0e01e119012e02]⟩,⟨2,0xf8f8567a3ef086,0x1011010200111,[.raw 2 0x1d77fd5 27 0x7d3001962f062b01962a012904a62246163c0f3c0e03c213012e02]⟩,⟨2,0x1c0c79eec0df506,0x100102111000,[.raw 2 0x37df57f 30 0x12e027d304b2f022c032b322a322414200a1f141814160a0f3c0e01e119]⟩,⟨2,0x11372c3ddc1127c,0x111001020011,[.raw 2 0x357dff5 39 0x42c012b01c823501d0a1c280e0a0d01e10f042c012b03902401c82350180a170a0f280e01e111]⟩,⟨2,0x13706eebfa63168,0x1000120111100,[.raw 2 0x1fdf55f 24 0x42c012b03902401c82350180a170a0f280e01e111012d02]⟩,⟨2,0xf16cd38911c216,0x1000110121100,[.raw 2 0x1fd775f 39 0x42c012b03902401c82350180a170a0f280e01e111042c012b01c823501d0a1c280e0a0d01e10f]⟩,⟨2,0x5f91cf31e74b26,0x1011010200110,[.raw 2 0x1d77fd7 15 0x1930012b012632221909012e020004]⟩,⟨2,0x157fc0fd6948d66,0x100101211001,[.raw 2 0x37ddd7d 15 0x12e0200041930012b012632221909]⟩]
def pts : List (ProductTerm t27.length) := [(0x4f22c3ca737f454,0,48),(0x102fbe5e02b20634,11,18),(0xa50527e2ee30a4,11,27),(0x3eebd8539252c7c,12,21),(0x1ef46bdcbe94d44,12,25),(0x5c8643ab38a398,12,43),(0x912d0261e1697b8,12,47),(0x10159a7f0a767c,13,22),(0x1f3274eecaf2150,13,34),(0x16d4455a20346c,13,44),(0x60d1165a9e16828,14,14),(0xd46b246fac22954,14,34),(0x1dadda38b4aa9cbc,14,36),(0x474ee3afd93c52,14,43),(0xa1314f07ee62ee,14,44),(0x1e7ac07bc6a34f8,14,45),(0x5fe61d593949d68,14,48),(0x1f287eafc4ee4b4,15,34),(0xf46def2e9f5cefc,15,36),(0x4c76f1d92f5e2,15,44),(0x5df97b10ad9714,16,29),(0xbb215eedcd36,16,43),(0x4413281fffd4e6,16,44),(0x159c63113e8912,17,44),(0x20499662d117a14,18,18),(0x289f0582516f4dc,18,24),(0x309cb09a3b2adc,18,27),(0x403c38ab5447f4,18,29),(0x2dbfa78e514d7dc,18,36),(0x480a050ec70988,18,43),(0x385bc6249fa0c8,18,44),(0x8c193aad5644302,18,45),(0x65932a048ce4f94,20,34),(0x480a050ec70988,20,43),(0x1e5c940f27bee2a,20,45),(0x19a053df2fde17c,21,34),(0x593d61b23e6cb18,22,34),(0xf0c751537a8818,22,36),(0x346d349d5b7de0,22,41),(0x3a6015df1707ca,22,44),(0x145a9e72bbda8b4,22,45),(0x4f405d1ba1390e,22,48),(0x2e00c263183534c,24,24),(0x2d10e13d80acf1c,24,34),(0x81ceeba9b29af90,24,36),(0x9be4dcf4312a34,24,40),(0x480a050ec70988,24,43),(0x942e5bd212642,24,44),(0x1a71fde25cd8838,24,45),(0x702161efdf557c2,24,48),(0x65fa1b584150ec8,26,36),(0x1281edd08abcc0,26,44),(0x22092960c77bbc,27,34),(0xdb50f31c3e562,27,39),(0xe7b4a45e362226,27,45),(0x1292ef15739070,28,29),(0xf04ac9d73c770d8,28,36),(0x117201986aec568,29,29),(0x8045a654d55a0,29,34),(0x58865ff60fa8cac,29,35),(0x62ae9df0f14b7d0,29,36),(0x49e5835db8fe60,29,43),(0x3aa1e1cecf100c,29,44),(0xf573e91992dc6,29,45),(0x461889feb82b116,29,46),(0x8c84e1447ca9b4c,29,48),(0x347d082caa1b8c4,33,34),(0x306ad5462d7faec,33,36),(0x2e32bd71c94804,34,43),(0x9ddfe68f28af34,34,44),(0x8506fe63fad722e,34,48),(0xf88a6f57a23998,36,43),(0x245418ccd48854,36,47),(0x12b6897e2e1f,38,39),(0x172299b63c202,38,44),(0x20cf6256c99de,39,39),(0x284060ea70f78,44,44),(0x3aa5a0e452c972c,47,47),(0xf3a8c8f04dde5,47,48)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 2
def width : ℕ := 82
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t27 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C05.N27

namespace W113Vega13.C05.N31
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t31
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t31.length := ⟨by decide +kernel⟩
def p : Fin 13 → CachedRows.Data := ![⟨2,0x29076518f3347a4788bc0,0x210010000111,[.raw 2 0x3df7fd5 19 0x13102032c022701261925141314120a117d0f]⟩,⟨2,0x4d48e2fda8db6028ae28,0x110010000112,[.raw 2 0x35f7fd7 8 0x131020128020c04]⟩,⟨2,0x165c3b46b9b269ccb7bd8,0x110010002110,[.raw 2 0x35f7fd7 13 0x1931012c012719070128020c04]⟩,⟨2,0xdb5837a16da2376c7060,0x1110010000112,[.raw 2 0x15f7fd7 8 0x131020c04012802]⟩,⟨2,0x1a27e477866fe874f4bf0,0x1110010002110,[.raw 2 0x15f7fd7 13 0x1931012c0127320c1909012802]⟩,⟨2,0x5ff7ed8baf195e6f5d68,0x1011010000121,[.raw 2 0x1d77fdd 34 0x12e0203902d272c242b642803f42507e82403902301c822461e461301a01204bf17]⟩,⟨2,0x1589bda001084e3148f64,0x1000120111100,[.raw 2 0x1fdf55f 28 0x19311930192f022c0127012601962432230a192818320c7d17012d02]⟩,⟨2,0x2c916ee3989458d7b398,0x1000110121100,[.raw 2 0x1fd775f 43 0x19311930192f022c0127012601962432230a192818320c7d17042c012b01c823501d0a1c280e0a0d01e10f]⟩,⟨2,0x11f50ba8fb09dfb84a184,0x100101111020,[.raw 2 0x37dd57f 34 0x3902d272c242b642803f42507e82403902301c822461e461301a01204bf17012e02]⟩,⟨2,0x17170f9da0aef67ee5a98,0x111001020011,[.raw 2 0x357dff5 43 0x42c012b01c823501d0a1c280e0a0d01e10f19311930192f022c0127012601962432230a192818320c7d17]⟩,⟨2,0xa43e16ee5b4dde4db8d0,0x1101112001,[.raw 2 0x3f5d5fd 13 0x128021931012c0127320c1909]⟩,⟨2,0x8eb650e6fb016bb41bdc,0x1010010100121,[.raw 2 0x1df77dd 27 0x12e0224022306322d032c032b0127192532240a1d0a1814123213]⟩,⟨2,0x537f3dc5d493afdbcafc,0x101001110021,[.raw 2 0x377d5fd 30 0x3231022c032b1928322532230a1d0a1914123213192e012c012732241909]⟩]
def pts : List (ProductTerm t31.length) := [(0x69f17959680fefbb1c1f0,10,30),(0xd3b3e81363d2c70929e20,12,18),(0x4c6dc879eb53acc47d62,13,43),(0x26ca3a3d07c1552fc160,14,14),(0x14478b9bf566098ba8368,14,29),(0x1c52361d8628e235b760,14,39),(0x14826512401318f939a8,14,43),(0x465da8504cdced8ad08c,14,44),(0x9e9468620b5a10062dea,15,43),(0x3b84b6f46a99372707580,16,35),(0x5f28ca60d8b2f07c5e0,16,44),(0xa79b5d29b9480012bb98,17,32),(0x911723b6103c4332534,17,43),(0x20601d86fb15057852230,18,18),(0x1c1d9e5f6a6c49a746d8,18,19),(0x11fef9d33d93c9d484ad8,18,21),(0x1022fd99b428003e41e30,18,22),(0x38be67c43401b65fcad00,18,29),(0x144712bb4b9583f3900c0,18,32),(0x28163f0bd450efbfe6fc,18,39),(0x2978d376ffda8370f3c40,19,35),(0x5ebb661d5a8f647e5630,19,43),(0x90b87381173b7a8e354,19,44),(0x5268d0040fa377cfc934,20,40),(0x3d95c74be613e1b4e558,21,23),(0x84e72e98684e65fcee38,21,24),(0x10ae66690d087dae68c48,21,25),(0x2871ac1f8de8454d47478,21,27),(0x2ceb92a855200af44de0,21,38),(0x133e5ce6ef2c81fd2cbc,21,44),(0x73e35ebbd0a568c42bc40,21,45),(0x3db6ac27ae1f64cd81d4,22,39),(0x919fa6cca71d9ab902888,22,49),(0x6a9b6eba11a672891da0,24,24),(0x4fd244b9283718448d640,24,40),(0x86232332038c865707e60,25,46),(0x16181247027077b39ed34,25,47),(0xb2ddbfd566e57d479588,26,32),(0x84908b16a0308344f3828,26,36),(0x59e50b3563977ed145fe0,26,37),(0x6a34507618ddabda4efc,26,44),(0x7299b7f862981921bf210,27,36),(0x1d6eb3537677c23c506c,27,44),(0x210c9359e927b8fc54048,28,32),(0x46db1217b33233603e8e0,28,34),(0x14a5dbcc66eb2174c0a4,28,39),(0x4b3997ea2aa6b22cb9d0,28,41),(0x19c6e0ae2a7aea1db2e,28,43),(0x4c7aa5d39e6e0ed4d144,28,44),(0x1737decf809cafc855400,29,29),(0x560f5c949a5afe5724bc,29,39),(0x3294961fec4caa9454318,29,45),(0x729b19b8fae91ddc8b754,29,49),(0x98b1f78ca5553e331460,30,36),(0x952518c71248f19902,30,43),(0x1d3560870ab2ab6ef8dc,30,44),(0x83b94eb701317e845a14,30,46),(0xa2114ecd40a5128dd2f78,31,36),(0x3e58b7baf5e7041dcb4,31,39),(0xdf61ae2b1c786b22651c,31,49),(0x2a8df1468940b2294412,32,43),(0x318dab55be93b04761760,33,37),(0x543591ea23ee167e3028,33,44),(0x21548918ae24f56df0df0,33,49),(0x167b47935bc4e0cbd8638,35,41),(0x1f67046b8245782e7c2f4,36,38),(0x2a06b2799f3eb0d4c4864,36,41),(0xd1b650ee6b3b70bf4eea,37,38),(0xb91c8d3324bcb051d3,38,43),(0x427476f9fa897cde6ce,38,44),(0x1986e777b882fd2922b8,38,46),(0xefd8473f54531123db6,39,43),(0x23e255771ec6e787e6,39,44),(0x1a466dc3c9b49977d2c,39,46),(0x61c22416cb4a5684fd8,39,47),(0x5f540a5dd69de2e02262,39,49),(0x9162f91b3658520118e,41,44),(0x563d6530e30aee921f2,43,43),(0x2c9e5a8d35ea1a1d055,43,49)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 1
def width : ℕ := 104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t31 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C05.N31

namespace W113Vega13.C05.N32
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t32.length := ⟨by decide +kernel⟩
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4460282d5fe15bf870,0x1000120111100,[.raw 2 0x1fdf55f 31 0x19630192f062c012704a62401fa230a1901aa180a0f01fa0c03c215012d02]⟩,⟨2,0x94ae7ae01db61d70,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12f02012d02]⟩,⟨2,0x349c7d244b9906b1f0,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013102]⟩,⟨2,0x2ed23b49b4f68b0340,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13102013002]⟩,⟨2,0x21435cb486abfea8b0,0x1011010000121,[.raw 2 0x1d77fdd 34 0x12e0203902d272c242b642803f42507e82403902301c822461e461301a01204bf17]⟩,⟨2,0x55e0326150d89d6f0,0x111021000011,[.raw 2 0x357dff5 31 0x12d02019630192f062c012704a62401fa230a1901aa180a0f01fa0c03c215]⟩,⟨2,0x2684c3cda168d6628,0x111011000021,[.raw 2 0x3575ffd 15 0x12d02192f012c012b01290127190b]⟩,⟨2,0x4d79c6f3dc14ce3e8,0x111001020011,[.raw 2 0x357dff5 46 0x42c012b01c823501d0a1c280e0a0d01e10f019630192f062c012704a62401fa230a1901aa180a0f01fa0c03c215]⟩,⟨2,0x4a57d6e0241fa0c20,0x1010010100121,[.raw 2 0x1df77dd 27 0x12e0224022306322d032c032b0127192532240a1d0a1814123213]⟩,⟨2,0xc6073d63ff568cae0,0x100101111020,[.raw 2 0x37dd57f 34 0x3902d272c242b642803f42507e82403902301c822461e461301a01204bf17012e02]⟩]
def pts : List (ProductTerm t32.length) := [(0x1b706f8a6023e529678,12,18),(0x31c8aedc03bdfb0db0,12,19),(0xe07d57d7be67b36830,13,35),(0x900005008acc67c36,13,44),(0x3066b0bbf0b8d06220,14,14),(0x229feb4e067f46dee,14,43),(0x2758f9dd4e0aae1a,14,44),(0x370832c6215587f8d0,14,45),(0x1ae6c5b785bbdd3aa,15,43),(0x9854c1d63900316b2c,17,34),(0x3b4b845d5ff9f16be0,18,29),(0x9fef838363d3f008c,18,34),(0x147d590e6737ac3e7d0,18,35),(0xb9b75f0f46d46a9a0,18,39),(0xbe5945a8a3c1aa8a0,18,44),(0xa7ff0d0c4e1790094,18,49),(0x3b0b252f82289861c0,19,34),(0x951456f10a8f03f878,19,49),(0x70f560cf1cbe8cf110,20,34),(0x142d7256b3fe25f02d0,20,35),(0x1106f5aa6a5cb6bf8a8,20,36),(0xa8aad67572dc6858a,20,44),(0x3b0c7c15b8f4a2d60,21,34),(0x398029fe3962c1c0,21,39),(0x6e7566ec1a4ce130a,21,44),(0xff31893de9676075e,21,45),(0x943ccae96ff0db8db0,22,37),(0x5378d317063dd2c270,23,34),(0x7a6b33e7304ffa7410,23,36),(0x121be19cefdd2f476,23,44),(0x1f06c8de259864e828,24,36),(0x164339236e15d58868,24,42),(0x6b37ec6b12e4642188,25,46),(0xbc33decbfe7a3a318,25,49),(0xd4ed3ddee7f070d700,26,34),(0xf629c9405e1b420218,26,36),(0xb3337d4eddb218d7cc,27,36),(0x3078812778508e90c6,27,45),(0xf70e9df1c7c2d27894,28,36),(0x376ade238d7f8529a0,28,37),(0x1dbc7ef99f8ad2b0,28,39),(0x52532eb0f03338ee30,28,45),(0x1295cf5c03b6c3ae0,29,29),(0x65041d402822552970,29,35),(0x1dbc7ef99f8ad2b0,29,39),(0x1f3575e3e5b9d7da0,29,43),(0x2e7686660948e9330,29,45),(0x58176c3a99d3718e7c,30,36),(0x323f42c299870bdc8,31,43),(0x885dbe8bb472d8cf0,32,32),(0x2514b52812209b7aa0,32,37),(0x26d554067860755b0,32,43),(0xe45922d59233514270,33,34),(0x14161b92674cc110e1c,33,36),(0x1f8729719b8a3a75e8,33,37),(0x249ba1c966bb9d948,33,43),(0x7ae7428a7d00fb476,33,44),(0x36f7051a24f1488e2,34,38),(0x1568a9c3c73ca8680,35,38),(0x3a009ceca6b875e68,35,39),(0x5cf8a120dacdb08f0,35,41),(0x2973c2f25e1aa33b56,36,38),(0x21dc88af944ed63dd2,36,41),(0x263ecd3b5b7006462,36,43),(0x1456204cb732c4d5a4,37,38),(0x1024f105c6ba73967,38,43),(0xbad6efb32f69d9e5,38,44),(0x56c416dcdcecff28,39,40),(0x90b6f36a4a2b54900,39,42),(0xe84e398a297be778,39,43),(0x8520a026aaa2d3b2,39,44),(0xf4f60faecc42bbcac,39,46),(0x2a57dd625565c37f4,39,49),(0x4f8be6be9a7d4b1408,40,40),(0x6bff7df0b945da4c,41,43),(0x6fc479b54c249f7319,42,45),(0x26b3d939dd913370,43,43),(0x41a163fd61ad8be04,43,46),(0x5b34db2b461cd102,44,44),(0xc402f05f77048537b,44,47),(0x2722c124bcb03f920,44,49)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 1
def width : ℕ := 93
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t32 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C05.N32

namespace W113Vega13.C05.N33
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t33.length := ⟨by decide +kernel⟩
def p : Fin 17 → CachedRows.Data := ![⟨2,0xd7031b12a676b30f4f488,0x1000120111100,[.raw 2 0x1fdf55f 24 0x42c012b03902401c82350180a170a0f280e01e111012d02]⟩,⟨2,0x2840be0c03b8372045c04,0x1102100111000,[.raw 2 0x17df57f 8 0x130020b04012a02]⟩,⟨2,0x5e60bc2273e84848ac118,0x111021000011,[.raw 2 0x357dff5 24 0x12d02042c012b03902401c82350180a170a0f280e01e111]⟩,⟨2,0xfdd7584ec8ea0d7dfaa4,0x12011000111,[.raw 2 0x3df5fd5 8 0x12a020130020b04]⟩,⟨2,0x2be4a583ca5f95d5e70d0,0x1002100111000,[.raw 2 0x1fdf57f 19 0x13002052d012c32230220161b021a0c0e3c0f]⟩,⟨2,0x4233f021193b53e21d850,0x1021010000111,[.raw 2 0x1f77fd5 35 0x12e0201af3002932d062c0127192503c22401fa2378200a1d0a1201960c320a02de19]⟩,⟨2,0x114cb0f54387f4beac760,0x110011002111,[.raw 2 0x35f5fd5 28 0x72c02de23042001921f021e041a02160212480e040d02ed15013002]⟩,⟨2,0x295eaab76ac329058bab0,0x110211000111,[.raw 2 0x35f5fd5 27 0x192f322d012b64240a20021f0c1b0219020f0a0e28075017013002]⟩,⟨2,0x5882d29fb69fdc6449108,0x120101111000,[.raw 2 0x37dd57f 35 0x1af3002932d062c0127192503c22401fa2378200a1d0a1201960c320a02de19012e02]⟩,⟨2,0x1120cb9896c1c4c087578,0x110211000110,[.raw 2 0x35f5fd7 17 0x192d012b0126322419090130012f012d06]⟩,⟨2,0x1b58a2606fe58252328c,0x1001100211000,[.raw 2 0x1f5fd7f 30 0x13002192f322d012b642401a0230a20021f0c1b0219020f0a0e28075019]⟩,⟨2,0x24162168f15fd2c8cab88,0x1001200111001,[.raw 2 0x1f7f57d 17 0x130012f012d06192d012b012632241909]⟩,⟨2,0x2e20aa8746a4747f772a4,0x111001020011,[.raw 2 0x357dff5 39 0x42c012b01c823501d0a1c280e0a0d01e10f042c012b03902401c82350180a170a0f280e01e111]⟩,⟨2,0x4e6b505cfa82c70843a4,0x10011200111,[.raw 2 0x3df5fd5 12 0x12a02240223060130020b04]⟩,⟨2,0x32e0db94698b27b5ffaf0,0x1010010100121,[.raw 2 0x1df77dd 33 0x12e0224022306643001c82d162c102b032701c82501c824461b1e135012029315]⟩,⟨2,0xeccf891912782b9e315c,0x1100100011120,[.raw 2 0x17dfd5f 42 0x48d301f2c1d2b09e224281d281814133c123c10140f02a20e089a0b05d5190130012d012a022402230a]⟩,⟨2,0x1c356fff77b55c77477b8,0x1011010100021,[.raw 2 0x1d777fd 27 0x130012e012d022402230a322d032c032b012964240a1f1e114b0f]⟩]
def pts : List (ProductTerm t33.length) := [(0x6af6103612c86373b2d78,0,39),(0x4083819dd0691fc54f18,11,39),(0x75738babae97bb3499ab0,13,18),(0x1e760602db574507b380c8,13,35),(0x122d19c22fc569d8f1728,13,44),(0x13f01ffb774694c687dfb0,14,14),(0x13f62d1d1adf7a920e014,14,39),(0x13a8702e17b127d102c6c,14,44),(0x2c48f64284867e7feb350,16,16),(0x5c89aa5ba6afde7c6480,16,18),(0x1d27860737dd781872d40,16,31),(0x1a46abb058b4eeb989590,16,44),(0x140cf4f61e4e88f9bf4618,16,47),(0x120bfd8d1d550b24b891c,17,44),(0xade609b6c658703e5c11c,17,48),(0x821a416139eb2cc9fd2c8,18,19),(0x8107033ba0d23f8a9e30,18,22),(0x7be652eb59a25d7c447c,18,41),(0xad1ad6ecdf0971816b64,19,43),(0x96a4d72ff4d8c989d2740,20,36),(0x33eae59a55c8e68b65e58,21,25),(0x379b83bcb803667ae8788,21,35),(0x40788337f827199389540,22,25),(0x1f06e9c168672cf48fc20,23,29),(0x1d78cc9e01c91590b1bb8,23,34),(0x196171a513c303997be8,23,43),(0x813d31996ccbea8a3a34,23,44),(0xcad927ed1a617846f3c0c,23,48),(0x7386845f9b964ab65a260,24,24),(0x75f864f15c3d14cfc566,24,43),(0x9e3961c6e031d6ced6af8,24,48),(0x2b8eb2a3d6cbe6dc7fed8,25,32),(0x1fbec5272bfe544e9f64,25,44),(0xe16fc19ecba98cce7c588,25,46),(0x117c419259644b218ddb38,26,34),(0x2bc922601ae55230885f78,26,36),(0x5544381cc294a96a79140,26,48),(0x19d47b983331ec60306a48,27,36),(0x1a3bb68d18ac9d6d005a0,27,48),(0x1d335335aca31254514048,28,36),(0xe598e82d39494d48788,29,39),(0x8b8bf66ce6f29c84cee8,29,40),(0x766a0f694d25a771c6ae,29,43),(0x2494c58beb7ea55683548,30,32),(0x3b04df3ef21cbb6782ae8,30,36),(0xfcbb194e679f9ff581698,31,34),(0x1d07fc860c5f457373d4,31,44),(0x33506d1430e5b219a3de0,32,32),(0x32527bfabe1a1b669bf0,32,39),(0x31c21bc7dcc694ee5408,32,43),(0x18b0a3b10fb6f3eeac640,33,34),(0x212aaa639dea1b647f8df0,33,36),(0x135a1a0a316a06f5dc748,33,44),(0x1d9d839d72fe64dedc5c4,34,39),(0x5fe716726752fe1c69e0c,35,38),(0x25058399f2748d21c4308,35,39),(0x5774a839a653c04b93a40,35,41),(0x10f6127828bb9b342bc574,36,38),(0xd1711aee6851797aecd70,36,41),(0x53a01b23ef26de2ce9b8a,36,43),(0x2a81a95525a91a81f61ca,37,38),(0x35739c6ba993a50325503,37,43),(0x1d233644da1ce7710b64,38,43),(0x3d79e0dfac3ec2a7a42,38,44),(0x37e5c6eb2807e8aea5ae6,38,45),(0x615ab7e1d88756bb35530,38,48),(0x2d9966c38f46ce371b0b,39,43),(0x53b36450b96fa2c454,39,44),(0x3c94945c2cd2fd7e33f1c,39,45),(0x16d8bbb3c53361cbcf12,41,43),(0x1dd79e2981d079d1891c,41,44),(0x30240c7acdee1d7181bde,41,45),(0x169111f0c8db65ab3b1d,43,43),(0x1b6e550bcd76b4e5d3c5,43,44),(0x6e3f0376ea1d3a206ab6,43,48)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 1
def width : ℕ := 106
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t33 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C05.N33

namespace W113Vega13.C05.N35
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t35.length := ⟨by decide +kernel⟩
def p : Fin 9 → CachedRows.Data := ![⟨2,0x9becb2ca6d7195b7bdba,0x1011010000121,[.raw 2 0x1d77fdd 39 0x12e0204d82f2d2c182b642804270af824039023039022282001fa1e281901fa1301f01209c91b]⟩,⟨2,0xe1a9969ed03943a631e2,0x110012000110,[.raw 2 0x35f7fd7 8 0x130020128020c04]⟩,⟨2,0xb30ab966c6725249c32,0x111001020011,[.raw 2 0x357dff5 39 0x42c012b01c823501d0a1c280e0a0d01e10f042c012b03902401c82350180a170a0f280e01e111]⟩,⟨2,0x4fa2d5d5fa33af8dbc1c,0x111021000011,[.raw 2 0x357dff5 24 0x12d02042c012b03902401c82350180a170a0f280e01e111]⟩,⟨2,0x5e8ff86e48491ff9785a,0x1010010100121,[.raw 2 0x1df77dd 34 0x12e02240223067d2f062c062b02273224141f281d1e180a170a133c120a1001af19]⟩,⟨2,0x32f541d323fc44af5fd6,0x1000120111100,[.raw 2 0x1fdf55f 24 0x42c012b03902401c82350180a170a0f280e01e111012d02]⟩,⟨2,0x349a4b7b60e369af4ac2,0x1000110121100,[.raw 2 0x1fd775f 39 0x42c012b03902401c82350180a170a0f280e01e111042c012b01c823501d0a1c280e0a0d01e10f]⟩,⟨2,0x8b1dc2ec6308485336ba,0x100101111020,[.raw 2 0x37dd57f 39 0x4d82f2d2c182b642804270af824039023039022282001fa1e281901fa1301f01209c91b012e02]⟩,⟨2,0x31aa9cc61d014c6d21b8,0x1001102111001,[.raw 2 0x1f5f57d 8 0x128020c04013002]⟩]
def pts : List (ProductTerm t35.length) := [(0x1f441a709221449adb76,0,39),(0x76f02fc1647335f6fc268,12,18),(0x1833c0aa2ad06f3810b54,12,27),(0x57aa1e94a376c45b32e8,13,18),(0x7b233fd7306f2c4601a,13,44),(0xa6716224475ef8fc80b8,14,14),(0x509c7d49e19873d4a138,14,18),(0xbf1e88fd7cf92a099ca,14,43),(0x13ad6b1b5ff1d8fc762,14,44),(0x3da29f3c0c201a8c5670,14,47),(0x987a1867f8ffc2ff705a,14,48),(0x4f798170a747467034c,15,43),(0x1503eb8b518d5216bc4a4,15,48),(0x12fad0ab4746db45665c,17,43),(0x4b51ca599163432a6ae,17,44),(0x6e04d3f0f3cc92546f70,18,18),(0x1c20cb4e8dafe1fcbe60,18,21),(0x51e408a2661cb057b110,18,22),(0x18e6b5b0bf3470b68a400,18,29),(0x882524f18c0c76f09c04,18,32),(0x230dd7ecb1fdb3c3e03a,18,39),(0x10dd7deedbc7a52670ca,18,44),(0xfcbca6f1be385fde12c,20,25),(0x1f134f2ef96e7e5bdef2,20,40),(0x2f5205242909b8b96302,21,40),(0x1fd779dc2e2a50b073e,21,44),(0x18e7c7c19bdf06994fab6,21,47),(0x11c69b8d9b0198515bdec,22,34),(0x25b83c7e0fec39015935c,22,36),(0x5ea40a4852137172c604,23,34),(0x2da99985a335e99c67c28,23,37),(0x162ea97e763249272aaa,23,43),(0x15f3386295bcad00f16a,23,44),(0x85305e01a0c052d5bce,23,47),(0x1a460047c45114b5470ea,24,37),(0x3063a25f31efcbc132c,24,39),(0x65d0eeecf469ebcf10a,24,43),(0x5ea40a4852137172c604,25,46),(0x2558bc9916732c1cc209c,26,34),(0x2b72f63ae42a213ad0208,26,36),(0x1cbf0c68400df34ce884,26,44),(0x17b935a8d719c1ce6704,27,32),(0x2a10719f7d90aa62f3a64,27,36),(0x61cb20d2f3f348b4c60c,27,37),(0xdf382d71b6105041870,27,44),(0x157b57664738f2c962fe0,27,47),(0x1bb1f59ae2d4374893c1c,28,36),(0xfcbca6f1be385fde12c,29,29),(0x31d59e05acd774a9ce2,29,44),(0x5efc6cd8402bd283edaa,29,45),(0x11181e1d1e036b907f072,29,47),(0x59401fd21df693a0fc0c,29,48),(0x6e9d1dd213d16ba3c248,30,36),(0x1cd1ffdd789ed9437eb8,31,32),(0x7d9a00b9df30bd6be0,31,34),(0xbe59763fb5a7df62efc,31,43),(0x6fca23b47eb197a9ecbc,32,32),(0x5a3b1cdf0c085ee5e80,32,41),(0x2b42fd3d9b946333ee6a0,33,34),(0xfc11824aaf5909a49de4,33,35),(0x70f2bc1bf6a4fcfc05868,33,36),(0x4dd5d22643bc9dc0e5e,33,43),(0x1c410312866cedae53d2,33,44),(0x268bdbf2669cc51fd828a,33,47),(0x77cc8ecead160a61bda8,34,38),(0x643cdb79538688e50666,34,39),(0x739541f1e43bdd4c95e8,35,41),(0xaacd0d0dd046eff710d6,36,38),(0x9628210ca8c522e7f1a4,36,41),(0x2f92b8e7f2e3aad1aa5e,36,43),(0x2a61291f12353b1791b,38,43),(0x2ca7cdcb43bfd2fcaa7,38,44),(0x16c031c15c8ef253a9f6,38,47),(0x3e482df5f4b39eccecbe,38,48),(0x19cf172de259be3b254,39,43),(0x2a8c42cc46e7f6fb503,39,44),(0xf2a0ff5b10b4d228c7c,39,45),(0x2c24e61e538b93b62813,39,48),(0xc402a1be25ec4c1fe43,40,41),(0x33c8798094f65af9d9f,41,43),(0x12845352573b5d6ca54,41,44),(0x2070cf1293c8e74f482,43,43),(0x761451907e2d1daf4b53e,46,48)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 2
def width : ℕ := 104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t35 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C05.N35

namespace W113Vega13.C05.N36
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t36.length := ⟨by decide +kernel⟩
def p : Fin 11 → CachedRows.Data := ![⟨2,0x41e60612c9a02303c,0x112011000110,[.raw 2 0x35f5fd7 11 0x192d012b01261907013002]⟩,⟨2,0x4160c1f790f49e83160,0x1021010000111,[.raw 2 0x1f77fd5 34 0x12e024b3001af2f062c0127192503c22401fa2350200a1d0a1c281201c80a02de19]⟩,⟨2,0x40ac29f79de118e2e00,0x110211000110,[.raw 2 0x35f5fd7 31 0x2932f0b2b062606a02432200a1f3c1b0a190a0f320e01c80704a617013002]⟩,⟨2,0x43bd20fa4580a612cf4,0x111021000011,[.raw 2 0x357dff5 24 0x12d02042c012b03902401c82350180a170a0f280e01e111]⟩,⟨2,0x8173d0e40626e50cbcc,0x120101111000,[.raw 2 0x37dd57f 34 0x4b3001af2f062c0127192503c22401fa2350200a1d0a1c281201c80a02de19012e02]⟩,⟨2,0x5dacf166546ec09a0c0,0x1000120111100,[.raw 2 0x1fdf55f 24 0x42c012b03902401c82350180a170a0f280e01e111012d02]⟩,⟨2,0x1005289202afeefa1e8,0x1000110121100,[.raw 2 0x1fd775f 39 0x42c012b03902401c82350180a170a0f280e01e111042c012b01c823501d0a1c280e0a0d01e10f]⟩,⟨2,0x21cf8ffc856202d976c,0x1002100111001,[.raw 2 0x1fdf57d 11 0x13002192d012b01261907]⟩,⟨2,0x1dcd93c2e667fec5010,0x111001020011,[.raw 2 0x357dff5 39 0x42c012b01c823501d0a1c280e0a0d01e10f042c012b03902401c82350180a170a0f280e01e111]⟩,⟨2,0x6aa342101ff0d1dc4,0x1001200111001,[.raw 2 0x1f7f57d 31 0x1300202932f0b2b062606a02432200a1f3c1b0a190a0f320e01c80704a617]⟩,⟨2,0x1e4069ff29202016f2c,0x1011010100021,[.raw 2 0x1d777fd 39 0x130012f012e022402230a1e2f042c032b64240420121f081b04190c131a11020e020d140b691b]⟩]
def pts : List (ProductTerm t36.length) := [(0x2d81a5179a59e50db16,0,39),(0x9673c48739200abb2d8,10,31),(0x176d2c0f79b35fc9c60,11,39),(0x6ab9d4b5b94c217dd68,12,14),(0x4ce198b8bfb594ccd88,12,27),(0x64976da0249ebd0cd0c,13,18),(0xd6e76218a1c4a98644,13,44),(0x975212a7884db88c884,13,47),(0xe805aea534dd3c04e08,14,14),(0x4440383b1b27c504da8,14,16),(0x56785e7e3214d9afe8,14,39),(0x7becc97e0433a7c154,14,44),(0x4e049cab8ff82ca0ec0,15,35),(0xeb5802b9e693e51e2c,15,44),(0x2084b268fcda6212c60,16,35),(0x603edea73dab134800,16,44),(0x14af77bcefae522590c,18,19),(0x14af77bcefae522590c,18,22),(0x851e073438e3806aa4c,18,29),(0x1256360c18153bf68c,18,32),(0x755491777eb3ec360a,18,38),(0x43222fa09f50768034,18,41),(0x26f1364110dd291f828,19,32),(0x945ffae5b6343091ce,19,43),(0x945ffae5b6343091ce,19,44),(0x208699941444c35dd40,21,24),(0x15cf7d4544d326ad4afe,21,47),(0x19bb508cd34e9dc9e368,22,36),(0x5623698de5e6875428,23,43),(0x618a4ef4729cc9062b8,23,47),(0xa0bf42206e7a6f93d6c,23,48),(0x347a584dc31f6feece0,24,24),(0xaf8c24c720b172fc00,24,38),(0x49f098f27924221614,24,43),(0x33a292bd0a642353450,24,48),(0x181c2ceddb74a490540,25,32),(0x2f8fee77b9f8b33a08,25,38),(0x142954c98db3b75a75e,25,47),(0x119cfe58510bec0b3148,26,36),(0x1115a6f7a889ad044db4,26,48),(0x2c3301447a4f0e302970,27,36),(0xc106d68c3330b7e04c,27,37),(0xe7ad028e2ff5e504c,27,43),(0x1382c23246eac2d902fa,27,47),(0x150a0f9f8e084d01c00,29,40),(0x3ad2a3bc359ec155c82,29,47),(0x2c2dd1875b99a70970,30,32),(0x15f44aab8443b8136368,30,34),(0x15a71b9b89361755b0,30,43),(0xd4a2b98f856375b65c,30,44),(0x10726bd6835b5b76ae40,31,34),(0x7b2435194b84699700,31,43),(0x277541efaac9ea8598,31,44),(0x3f474d49ea85101fc50,32,32),(0x2f183c61572ae2a48,32,41),(0x7fdb884eb7cb2ee2d4,32,44),(0x55a8feb460f2287c5b0,33,35),(0x2d351b8d333930397c98,33,36),(0x1dce917749ea09a4d08,34,39),(0x3d76177ab0f0aaee2c8,35,38),(0x74f699641ff99805aa8,35,41),(0xdb2c97f059f9daa5190,36,38),(0xb15840e6d6298995ac8,36,41),(0x1331e39aa4fae5aa96,38,43),(0x37a02640767ef01ebad,38,47),(0x2c0ae026d1cf92f802c,38,48),(0x18fc95e225adba844c,39,43),(0xed95842fe9c7c225c5,39,45),(0x548dc83735e4013a50,40,41),(0x2282e20379a0cf0711,41,43),(0x5b1aef874098efe23,41,44),(0x7ebd1509fcf9c6be4c,41,45),(0xedf28afb83d3fe8229,41,47),(0x913d1625df6fc9505,43,43),(0x1a07524aabb4640999,43,44),(0x5d3ebaa422e4d54d9e,43,47),(0x19e66f3458c7619676a,44,45),(0x10f5ee64829d909d657,44,47)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 1
def width : ℕ := 97
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t36 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C05.N36

namespace W113Vega13.C05
open FlatCases
theorem solve4 : AffineWireTree.Solves t4 goal := N4.conclusion
theorem solve5 : AffineWireTree.Solves t5 goal := N5.conclusion
theorem solve3 : AffineWireTree.Solves t3 goal := AffineWireTree.combine t3 l3 goal solve4 solve5
theorem solve6 : AffineWireTree.Solves t6 goal := N6.conclusion
theorem solve2 : AffineWireTree.Solves t2 goal := AffineWireTree.combine t2 l2 goal solve3 solve6
theorem solve9 : AffineWireTree.Solves t9 goal := N9.conclusion
theorem solve13 : AffineWireTree.Solves t13 goal := N13.conclusion
theorem solve14 : AffineWireTree.Solves t14 goal := N14.conclusion
theorem solve12 : AffineWireTree.Solves t12 goal := AffineWireTree.combine t12 l12 goal solve13 solve14
theorem solve16 : AffineWireTree.Solves t16 goal := N16.conclusion
theorem solve17 : AffineWireTree.Solves t17 goal := N17.conclusion
theorem solve15 : AffineWireTree.Solves t15 goal := AffineWireTree.combine t15 l15 goal solve16 solve17
theorem solve11 : AffineWireTree.Solves t11 goal := AffineWireTree.combine t11 l11 goal solve12 solve15
theorem solve18 : AffineWireTree.Solves t18 goal := N18.conclusion
theorem solve10 : AffineWireTree.Solves t10 goal := AffineWireTree.combine t10 l10 goal solve11 solve18
theorem solve8 : AffineWireTree.Solves t8 goal := AffineWireTree.combine t8 l8 goal solve9 solve10
theorem solve19 : AffineWireTree.Solves t19 goal := N19.conclusion
theorem solve7 : AffineWireTree.Solves t7 goal := AffineWireTree.combine t7 l7 goal solve8 solve19
theorem solve1 : AffineWireTree.Solves t1 goal := AffineWireTree.combine t1 l1 goal solve2 solve7
theorem solve22 : AffineWireTree.Solves t22 goal := N22.conclusion
theorem solve25 : AffineWireTree.Solves t25 goal := N25.conclusion
theorem solve26 : AffineWireTree.Solves t26 goal := N26.conclusion
theorem solve24 : AffineWireTree.Solves t24 goal := AffineWireTree.combine t24 l24 goal solve25 solve26
theorem solve27 : AffineWireTree.Solves t27 goal := N27.conclusion
theorem solve23 : AffineWireTree.Solves t23 goal := AffineWireTree.combine t23 l23 goal solve24 solve27
theorem solve21 : AffineWireTree.Solves t21 goal := AffineWireTree.combine t21 l21 goal solve22 solve23
theorem solve31 : AffineWireTree.Solves t31 goal := N31.conclusion
theorem solve32 : AffineWireTree.Solves t32 goal := N32.conclusion
theorem solve30 : AffineWireTree.Solves t30 goal := AffineWireTree.combine t30 l30 goal solve31 solve32
theorem solve33 : AffineWireTree.Solves t33 goal := N33.conclusion
theorem solve29 : AffineWireTree.Solves t29 goal := AffineWireTree.combine t29 l29 goal solve30 solve33
theorem solve35 : AffineWireTree.Solves t35 goal := N35.conclusion
theorem solve36 : AffineWireTree.Solves t36 goal := N36.conclusion
theorem solve34 : AffineWireTree.Solves t34 goal := AffineWireTree.combine t34 l34 goal solve35 solve36
theorem solve28 : AffineWireTree.Solves t28 goal := AffineWireTree.combine t28 l28 goal solve29 solve34
theorem solve20 : AffineWireTree.Solves t20 goal := AffineWireTree.combine t20 l20 goal solve21 solve28
theorem solve0 : AffineWireTree.Solves t0 goal := AffineWireTree.combine t0 l0 goal solve1 solve20
theorem solved : ChildRouter.SolvesCell 5 := CanonicalCaseTable.transfer 5 true solve0
end W113Vega13.C05


namespace W113Vega13.ReleaseChild
open scoped BigOperators
open FiveBitIndex CanonicalCaseTable ChildRouter
theorem pair0 (w : Vertex → ℝ) : pairMass w 0 = w (p 0) + w (p 1) := by
  change (∑ z ∈ ({p 0, p 1} : Finset Vertex), w z) = _
  rw [Finset.sum_insert (by decide : p 0 ∉ ({p 1} : Finset Vertex)), Finset.sum_singleton]
theorem pair1 (w : Vertex → ℝ) : pairMass w 1 = w (p 0) + w (p 4) := by
  change (∑ z ∈ ({p 4, p 0} : Finset Vertex), w z) = _
  rw [Finset.sum_insert (by decide : p 4 ∉ ({p 0} : Finset Vertex)), Finset.sum_singleton]
  exact add_comm _ _
theorem pair2 (w : Vertex → ℝ) : pairMass w 2 = w (p 1) + w (p 2) := by
  change (∑ z ∈ ({p 1, p 2} : Finset Vertex), w z) = _
  rw [Finset.sum_insert (by decide : p 1 ∉ ({p 2} : Finset Vertex)), Finset.sum_singleton]
theorem pair3 (w : Vertex → ℝ) : pairMass w 3 = w (p 2) + w (p 3) := by
  change (∑ z ∈ ({p 2, p 3} : Finset Vertex), w z) = _
  rw [Finset.sum_insert (by decide : p 2 ∉ ({p 3} : Finset Vertex)), Finset.sum_singleton]
theorem pair4 (w : Vertex → ℝ) : pairMass w 4 = w (p 3) + w (p 4) := by
  change (∑ z ∈ ({p 3, p 4} : Finset Vertex), w z) = _
  rw [Finset.sum_insert (by decide : p 3 ∉ ({p 4} : Finset Vertex)), Finset.sum_singleton]

private theorem solve (c : Fin 32) (hc : flag c 1 = false ∧ flag c 2 = true ∧ flag c 0 = false ∧ flag c 3 = false ∧ flag c 4 = true) : SolvesCell c := by
  fin_cases c
  · exact False.elim ((by decide : ¬ (flag (0 : Fin 32) 1 = false ∧ flag (0 : Fin 32) 2 = true ∧ flag (0 : Fin 32) 0 = false ∧ flag (0 : Fin 32) 3 = false ∧ flag (0 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (1 : Fin 32) 1 = false ∧ flag (1 : Fin 32) 2 = true ∧ flag (1 : Fin 32) 0 = false ∧ flag (1 : Fin 32) 3 = false ∧ flag (1 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (2 : Fin 32) 1 = false ∧ flag (2 : Fin 32) 2 = true ∧ flag (2 : Fin 32) 0 = false ∧ flag (2 : Fin 32) 3 = false ∧ flag (2 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (3 : Fin 32) 1 = false ∧ flag (3 : Fin 32) 2 = true ∧ flag (3 : Fin 32) 0 = false ∧ flag (3 : Fin 32) 3 = false ∧ flag (3 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (4 : Fin 32) 1 = false ∧ flag (4 : Fin 32) 2 = true ∧ flag (4 : Fin 32) 0 = false ∧ flag (4 : Fin 32) 3 = false ∧ flag (4 : Fin 32) 4 = true)) hc)
  · exact C05.solved
  · exact False.elim ((by decide : ¬ (flag (6 : Fin 32) 1 = false ∧ flag (6 : Fin 32) 2 = true ∧ flag (6 : Fin 32) 0 = false ∧ flag (6 : Fin 32) 3 = false ∧ flag (6 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (7 : Fin 32) 1 = false ∧ flag (7 : Fin 32) 2 = true ∧ flag (7 : Fin 32) 0 = false ∧ flag (7 : Fin 32) 3 = false ∧ flag (7 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (8 : Fin 32) 1 = false ∧ flag (8 : Fin 32) 2 = true ∧ flag (8 : Fin 32) 0 = false ∧ flag (8 : Fin 32) 3 = false ∧ flag (8 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (9 : Fin 32) 1 = false ∧ flag (9 : Fin 32) 2 = true ∧ flag (9 : Fin 32) 0 = false ∧ flag (9 : Fin 32) 3 = false ∧ flag (9 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (10 : Fin 32) 1 = false ∧ flag (10 : Fin 32) 2 = true ∧ flag (10 : Fin 32) 0 = false ∧ flag (10 : Fin 32) 3 = false ∧ flag (10 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (11 : Fin 32) 1 = false ∧ flag (11 : Fin 32) 2 = true ∧ flag (11 : Fin 32) 0 = false ∧ flag (11 : Fin 32) 3 = false ∧ flag (11 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (12 : Fin 32) 1 = false ∧ flag (12 : Fin 32) 2 = true ∧ flag (12 : Fin 32) 0 = false ∧ flag (12 : Fin 32) 3 = false ∧ flag (12 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (13 : Fin 32) 1 = false ∧ flag (13 : Fin 32) 2 = true ∧ flag (13 : Fin 32) 0 = false ∧ flag (13 : Fin 32) 3 = false ∧ flag (13 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (14 : Fin 32) 1 = false ∧ flag (14 : Fin 32) 2 = true ∧ flag (14 : Fin 32) 0 = false ∧ flag (14 : Fin 32) 3 = false ∧ flag (14 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (15 : Fin 32) 1 = false ∧ flag (15 : Fin 32) 2 = true ∧ flag (15 : Fin 32) 0 = false ∧ flag (15 : Fin 32) 3 = false ∧ flag (15 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (16 : Fin 32) 1 = false ∧ flag (16 : Fin 32) 2 = true ∧ flag (16 : Fin 32) 0 = false ∧ flag (16 : Fin 32) 3 = false ∧ flag (16 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (17 : Fin 32) 1 = false ∧ flag (17 : Fin 32) 2 = true ∧ flag (17 : Fin 32) 0 = false ∧ flag (17 : Fin 32) 3 = false ∧ flag (17 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (18 : Fin 32) 1 = false ∧ flag (18 : Fin 32) 2 = true ∧ flag (18 : Fin 32) 0 = false ∧ flag (18 : Fin 32) 3 = false ∧ flag (18 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (19 : Fin 32) 1 = false ∧ flag (19 : Fin 32) 2 = true ∧ flag (19 : Fin 32) 0 = false ∧ flag (19 : Fin 32) 3 = false ∧ flag (19 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (20 : Fin 32) 1 = false ∧ flag (20 : Fin 32) 2 = true ∧ flag (20 : Fin 32) 0 = false ∧ flag (20 : Fin 32) 3 = false ∧ flag (20 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (21 : Fin 32) 1 = false ∧ flag (21 : Fin 32) 2 = true ∧ flag (21 : Fin 32) 0 = false ∧ flag (21 : Fin 32) 3 = false ∧ flag (21 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (22 : Fin 32) 1 = false ∧ flag (22 : Fin 32) 2 = true ∧ flag (22 : Fin 32) 0 = false ∧ flag (22 : Fin 32) 3 = false ∧ flag (22 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (23 : Fin 32) 1 = false ∧ flag (23 : Fin 32) 2 = true ∧ flag (23 : Fin 32) 0 = false ∧ flag (23 : Fin 32) 3 = false ∧ flag (23 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (24 : Fin 32) 1 = false ∧ flag (24 : Fin 32) 2 = true ∧ flag (24 : Fin 32) 0 = false ∧ flag (24 : Fin 32) 3 = false ∧ flag (24 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (25 : Fin 32) 1 = false ∧ flag (25 : Fin 32) 2 = true ∧ flag (25 : Fin 32) 0 = false ∧ flag (25 : Fin 32) 3 = false ∧ flag (25 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (26 : Fin 32) 1 = false ∧ flag (26 : Fin 32) 2 = true ∧ flag (26 : Fin 32) 0 = false ∧ flag (26 : Fin 32) 3 = false ∧ flag (26 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (27 : Fin 32) 1 = false ∧ flag (27 : Fin 32) 2 = true ∧ flag (27 : Fin 32) 0 = false ∧ flag (27 : Fin 32) 3 = false ∧ flag (27 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (28 : Fin 32) 1 = false ∧ flag (28 : Fin 32) 2 = true ∧ flag (28 : Fin 32) 0 = false ∧ flag (28 : Fin 32) 3 = false ∧ flag (28 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (29 : Fin 32) 1 = false ∧ flag (29 : Fin 32) 2 = true ∧ flag (29 : Fin 32) 0 = false ∧ flag (29 : Fin 32) 3 = false ∧ flag (29 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (30 : Fin 32) 1 = false ∧ flag (30 : Fin 32) 2 = true ∧ flag (30 : Fin 32) 0 = false ∧ flag (30 : Fin 32) 3 = false ∧ flag (30 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (31 : Fin 32) 1 = false ∧ flag (31 : Fin 32) 2 = true ∧ flag (31 : Fin 32) 0 = false ∧ flag (31 : Fin 32) 3 = false ∧ flag (31 : Fin 32) 4 = true)) hc)

theorem group : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro w h1 h2 h0 h3 h4 hn hm hp h10 h30 h43 hP hQ hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hQ
  have hw : Admissible w := ⟨hn, hm, hp, h10, h30, h43, hP, hQ', hI⟩
  have hs : SparseHalf w := by
    apply route (P := fun c => flag c 1 = false ∧ flag c 2 = true ∧ flag c 0 = false ∧ flag c 3 = false ∧ flag c 4 = true) solve w hw
    refine ⟨?_ , ?_ , ?_ , ?_ , ?_ ⟩
    · rw [reconstruct]
      simp only [chosen, pair1, decide_eq_false (not_le.mpr h1)]
    · rw [reconstruct]
      simp only [chosen, pair2, decide_eq_true h2]
    · rw [reconstruct]
      simp only [chosen, pair0, decide_eq_false (not_le.mpr h0)]
    · rw [reconstruct]
      simp only [chosen, pair3, decide_eq_false (not_le.mpr h3)]
    · rw [reconstruct]
      simp only [chosen, pair4, decide_eq_true h4]
  obtain ⟨s, hs0, hsm, hcost⟩ := hs
  refine ⟨s, hs0, hsm, ?_⟩
  rw [quadratic_eq_classical] at hcost
  exact hcost
end W113Vega13.ReleaseChild

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1.H3 := W113Vega13.ReleaseChild.group
