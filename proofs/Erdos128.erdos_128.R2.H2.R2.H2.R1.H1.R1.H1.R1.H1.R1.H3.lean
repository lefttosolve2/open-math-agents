import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1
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


namespace W113Vega13.C01
open QuadraticCertificate FlatCases
def t0 := roots 1 true
def l0 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t1 := AffineClosure.positive t0 l0
def t14 := AffineClosure.negative t0 l0
def l1 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2 := AffineClosure.positive t1 l1
def t7 := AffineClosure.negative t1 l1
def l2 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3 := AffineClosure.positive t2 l2
def t6 := AffineClosure.negative t2 l2
def l3 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t4 := AffineClosure.positive t3 l3
def t5 := AffineClosure.negative t3 l3
def l7 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t8 := AffineClosure.positive t7 l7
def t11 := AffineClosure.negative t7 l7
def l8 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9 := AffineClosure.positive t8 l8
def t10 := AffineClosure.negative t8 l8
def l11 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t12 := AffineClosure.positive t11 l11
def t13 := AffineClosure.negative t11 l11
def l14 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t15 := AffineClosure.positive t14 l14
def t48 := AffineClosure.negative t14 l14
def l15 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t16 := AffineClosure.positive t15 l15
def t19 := AffineClosure.negative t15 l15
def l16 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t17 := AffineClosure.positive t16 l16
def t18 := AffineClosure.negative t16 l16
def l19 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t20 := AffineClosure.positive t19 l19
def t31 := AffineClosure.negative t19 l19
def l20 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t21 := AffineClosure.positive t20 l20
def t28 := AffineClosure.negative t20 l20
def l21 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t22 := AffineClosure.positive t21 l21
def t23 := AffineClosure.negative t21 l21
def l23 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t24 := AffineClosure.positive t23 l23
def t27 := AffineClosure.negative t23 l23
def l24 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t25 := AffineClosure.positive t24 l24
def t26 := AffineClosure.negative t24 l24
def l28 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t29 := AffineClosure.positive t28 l28
def t30 := AffineClosure.negative t28 l28
def l31 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t32 := AffineClosure.positive t31 l31
def t45 := AffineClosure.negative t31 l31
def l32 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t33 := AffineClosure.positive t32 l32
def t44 := AffineClosure.negative t32 l32
def l33 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t34 := AffineClosure.positive t33 l33
def t41 := AffineClosure.negative t33 l33
def l34 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t35 := AffineClosure.positive t34 l34
def t36 := AffineClosure.negative t34 l34
def l36 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t37 := AffineClosure.positive t36 l36
def t40 := AffineClosure.negative t36 l36
def l37 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t38 := AffineClosure.positive t37 l37
def t39 := AffineClosure.negative t37 l37
def l41 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t42 := AffineClosure.positive t41 l41
def t43 := AffineClosure.negative t41 l41
def l45 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t46 := AffineClosure.positive t45 l45
def t47 := AffineClosure.negative t45 l45
def l48 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t49 := AffineClosure.positive t48 l48
def t60 := AffineClosure.negative t48 l48
def l49 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t50 := AffineClosure.positive t49 l49
def t59 := AffineClosure.negative t49 l49
def l50 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t51 := AffineClosure.positive t50 l50
def t54 := AffineClosure.negative t50 l50
def l51 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,-1]
def t52 := AffineClosure.positive t51 l51
def t53 := AffineClosure.negative t51 l51
def l54 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t55 := AffineClosure.positive t54 l54
def t56 := AffineClosure.negative t54 l54
def l56 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t57 := AffineClosure.positive t56 l56
def t58 := AffineClosure.negative t56 l56
def l60 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t61 := AffineClosure.positive t60 l60
def t66 := AffineClosure.negative t60 l60
def l61 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t62 := AffineClosure.positive t61 l61
def t65 := AffineClosure.negative t61 l61
def l62 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t63 := AffineClosure.positive t62 l62
def t64 := AffineClosure.negative t62 l62
end W113Vega13.C01

namespace W113Vega13.C01.N4
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4.length := ⟨by decide +kernel⟩
def p : Fin 9 → CachedRows.Data := ![⟨2,0x14659cfe69375691134f0,0x1100100111200,[.raw 2 0x17df57f 8 0x12c020c04012a02]⟩,⟨2,0x14b994fbef7d9ecafc488,0x210010000111,[.raw 2 0x3df7fd5 19 0x12e02032b0129022719250a13141214117d0f]⟩,⟨2,0x64d36908b9c05146b2aa,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12f02012c020604]⟩,⟨2,0x546cd18dc1846967611c,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020604012f02]⟩,⟨2,0x62c447d8b9649266f3e4,0x110020000111,[.raw 2 0x35fffd5 28 0x12e02092b01290e27092601c8240a21281d5a193218018c1704bf15]⟩,⟨2,0x2703ca343422521a86ce,0x1201101111000,[.raw 2 0x1f5d57f 19 0x32b0129022719250a13141214117d0f012e02]⟩,⟨2,0x327f0673b1e5e5038bdc,0x100100111200,[.raw 2 0x37df57f 8 0x12c02012a020c04]⟩,⟨2,0x6bd0cc9e4e41f78299f0,0x100100121100,[.raw 2 0x37df75f 32 0x12c0201c82f102b032804270426039024501d46190a175a151e0e3c0d03a919]⟩,⟨2,0x6f2479c57c895253cdae,0x110101020011,[.raw 2 0x35ddff5 32 0x12b78243c230221181d0a0e020d410f062b012602ac230a1a78183c0e02c50d]⟩]
def pts : List (ProductTerm t4.length) := [(0x22b04d1585a62aa1b66fc,12,19),(0x2221e9eca8e46d1426c18,12,32),(0x2dddf627caf28a8a14e,13,43),(0x1a933555f7767df105832,13,46),(0x23ef5f56450fafbab2e8,14,18),(0xdab4072ca4bc431e5d68,14,19),(0x143556b2920bd6a1c356,14,43),(0x2b9f1995fdd703e6a94a,14,45),(0x1c617fc072824fc4a6c4,15,43),(0x8af05be05212b7bf803c,16,29),(0x154562f8804616fc78c0,16,43),(0x3df8fda92a2cbab857a6,16,46),(0x20cc7bd942de74d77292,17,39),(0x262163d68edf4db82e90,18,22),(0xb2bf6b302fd05b6aa02c,18,29),(0x150386262ceb1cc2c0ba,18,39),(0x4b256c27577bf3a9b12,18,40),(0x226f0553878bfa4fc656,18,43),(0x131aec1f7a127557d4c3c,18,47),(0x665aacb8ee241085043c,19,19),(0x792ca77894cedddbadd8,19,21),(0x76c25d8841faece42378,19,29),(0x99c4dd3e7757e352a6ac,19,32),(0x31cd94aabc9ef57b01f8,19,43),(0x88daf6964a4fa42fc5f4,20,25),(0x90eb9b49860910d734c,20,28),(0x508f2237c88be6f1b55c,20,30),(0x2c5ca54f609e6b5fdbcd0,20,34),(0x812c0c17d343eb66dbe4,20,35),(0x3ac955a3cd6c16013db0,21,25),(0x84a6cd22faf9327657a4,21,34),(0x159330b283c86197d746c,21,35),(0x558058aef9c6003bdec00,21,36),(0xb33945c60f99d6da9044,22,22),(0x8af76bfd10ed0501dbe8,22,25),(0x1b87e3c5149a19a90cea,22,40),(0x23d6cc20d48a5f7facc4,23,23),(0x1774fce7788c686613a8,23,25),(0x112f73b133cb8f0b2bd0,23,29),(0xcafb0375afff8fc41c5a,23,42),(0x1a88620f38ad34c0ee18,24,25),(0x2ab30324e90591c0da34,24,29),(0x224ee898a580210669f0c,24,44),(0x68eb9faec6395451d104,25,28),(0xf106a36897eecd0e206,25,43),(0x420fcbb82856495a2dbc,26,29),(0x44077de3b2ecfd574ce4,26,34),(0x3f11885bff6986aa59050,26,36),(0x75de68adf13adefa544,26,43),(0x241243c445488a0447b8,27,29),(0x12c4e12b52f6df846c05c,27,34),(0x33963198774c22c553bf8,27,46),(0x1021957bb2f07a3054264,28,29),(0x308283e1bab334a723160,28,36),(0x2ba6fe37ba2f873d6520,29,30),(0x646c1e1936b913b62118,29,31),(0x2307db997dab2b67f22,29,40),(0x5d70afde4c58adca2631c,30,36),(0x66785c6421f72190450,30,43),(0xad0ca14897cfbe11a5b6,31,45),(0x1413cae754ecfd13258ec,31,46),(0x6d3952f54fa7c373af38,32,32),(0xe0f997034235bce0084,32,39),(0x11bd19f956cb6f467d82,32,43),(0x283e07d3067384bf0e908,33,34),(0xc12d2b80ba94f09d1fa4,33,36),(0x1e4679e584ab64c3c780,33,39),(0x2108c1c880a440a7bbba,33,43),(0x347d4a5ed636f71cbb0,35,38),(0x3d86facd8518ba827b72,36,38),(0x37bb5850fec78dddbc84,36,40),(0x7feadcc2713ee5ec0e92,36,41),(0x1bc07526495003eba384,38,44),(0x165251f1052f80a860,39,39),(0x946ba63b102b29558a57,39,42),(0x15a93344b35d9cdd5f39,39,44),(0x66378e672fc00fe227b8,39,47),(0x789ada3ae0b1a2ff67,40,40),(0x30f985702be7ac705e6a,40,42),(0x147fc98358165d625dd,40,43),(0x14a359a17f9c28f99691,40,47),(0x3525f5c91a83f956a70a,43,46),(0x261170004f386c4bf7931,45,47)]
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
theorem conclusion : AffineWireTree.Solves t4 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C01.N4

namespace W113Vega13.C01.N5
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5.length := ⟨by decide +kernel⟩
def p : Fin 11 → CachedRows.Data := ![⟨2,0xca9a59a6d3dc9fd47f0,0x100101211000,[.raw 2 0x37ddd7f 19 0x12f02052e0a22021d0218021604150a0c0f0f]⟩,⟨2,0x6c40de8342b3fa4509c,0x1100100111200,[.raw 2 0x17df57f 8 0x12c020c04012a02]⟩,⟨2,0xb883300e1fb4523a714,0x210010000111,[.raw 2 0x3df7fd5 19 0x12e02032b0129022719250a13141214117d0f]⟩,⟨2,0x358a6d0466468d77d06,0x1210010000111,[.raw 2 0x1df7fd5 10 0x12e020c04012f020904]⟩,⟨2,0x314731e04f318aa683e,0x100100111200,[.raw 2 0x37df57f 8 0x12c02012a020c04]⟩,⟨2,0x1f4da9dd5bd328a9a24,0x1100100121100,[.raw 2 0x17df75f 13 0x12c020c04012b192a01291907]⟩,⟨2,0x7146a6629cff7045556,0x110101020011,[.raw 2 0x35ddff5 38 0x192f192e012b46240a230221181d0a15020d320c4115062b012602ac230a1a78183c0e02c50d]⟩,⟨2,0x1ded6d45c602b4c5d24,0x1001010121100,[.raw 2 0x1f7775f 38 0x62b012602ac230a1a78183c0e02c50d192f192e012b46240a230221181d0a15020d320c4115]⟩,⟨2,0x1befa6fa273a200d4b6,0x1011011000211,[.raw 2 0x1d75ff5 8 0x12a020c04012c02]⟩,⟨2,0xf3f09b060b85767b74,0x1000110121100,[.raw 2 0x1fd775f 56 0x3c2f3c2e0a2c032b0196240219361802171c150210020f040e780c01911b042b01c3230220011e511d011c021a01160113290e020d01cd17]⟩,⟨2,0x723895853891aa0764,0x111001020011,[.raw 2 0x357dff5 56 0x42b01c3230220011e511d011c021a01160113290e020d01cd173c2f3c2e0a2c032b0196240219361802171c150210020f040e780c01911b]⟩]
def pts : List (ProductTerm t5.length) := [(0x4b228eec1cb942d1d84,0,41),(0xe4b02822203e547854,12,13),(0x15dbd73de382aca92e50,12,14),(0xd54a831499882ae9d8c,12,19),(0xf5544c8ef52305c1f0,13,29),(0x4c6a5a2bb5a89bfd2a,13,43),(0x824fe782a908a5b483c,13,46),(0x117b05fad2704810ec4,14,14),(0x6134a378824ec36068,14,19),(0x8a7cf77c68200da350,14,39),(0xb2ce9eb1b30fe40c24,14,43),(0xc519154ef91d50cec2,15,43),(0x32fff391035ff00106c,16,29),(0x14a7934ed26c3a0f43e,16,43),(0x6ac77fe9689ae0fc56a,16,46),(0x3da92d8b313b5cfc220,17,17),(0x181739612609f982454,17,39),(0xab2c6f4bd523b35ad7c,17,47),(0x1f4a6312dda9fe5e064,18,18),(0x2fc8eb69b01de8c734,18,31),(0x1cda3afc05129029ce,18,39),(0x9c8db5ecc1845f81ac,18,40),(0x14f18dd5143c08fb222,18,43),(0x8c887e698f4e785ae58,18,45),(0x6ad675ed29989a2f430,19,29),(0xf2262f866af457228,19,32),(0x625f2d5cac18aae3228,19,33),(0xe01ed478b738ea27d4,19,43),(0x121977414ac85bab660,20,21),(0xa09be67769f47b137a8,20,22),(0x36e3f6f24d51bc9d620,20,28),(0xdee832a670ebc0ae124,20,35),(0x6fa996fd93f80b4c1e,20,42),(0x1e9b7032169662871b6,20,46),(0x2bbe588b50ed642b640,21,25),(0x98ea34c5dd93764caf8,21,34),(0x9c699dc126fa2881980,21,36),(0x3e48f4abd188f8bceb0,22,22),(0x16e7d9feb61e30cb47c,22,25),(0x112fc53afa002ea884,22,29),(0xe146e5bbd73a2969cf8,22,34),(0x35d49fb7cab71d116308,22,36),(0x393c51b3a91016682a,22,40),(0x547f85157737425e60,22,41),(0x7dead22cc1cf0350ce8,24,24),(0x381f2624e0f66f1c14,24,25),(0x10f12bce6b57fa2832,24,42),(0x15abefa604c9a9f4ab22,24,46),(0xfd92fcb2e7554f57cc,25,32),(0xa77d49168b03c775294,26,36),(0x1b2adc3a6463ac50f0,26,43),(0x2dd2f7d2a99269156,27,43),(0x9b4fc6a6d5f399d2d0a,27,45),(0x807d7edb656b43e8442,27,46),(0x9e14cd99cfed0af0a78,28,29),(0xa87746443c2b5f4a98,28,43),(0x30dbdbdffec54a69128,29,30),(0x2aacbd1e3149ded8da4,29,32),(0xcd7eb9706e5c3764,29,33),(0x141ee13112309ddce90,29,39),(0x34774b36b96c9fcd26,29,41),(0x1ade76ce83022ff958b0,30,36),(0x37c3ed8f9b2dcbbb68,30,43),(0x1bfbc62e103f8684cd62,31,46),(0x10cb55fab4e0494c9f4,32,32),(0x13a15b3f1081ff69dd3c,32,36),(0x44ba9135df67fe85dc,32,39),(0xa772b9cde8b8ee97db0,33,36),(0xbeb1050bcf54b59dc0,33,43),(0x2d087a1f84ff033f132,33,47),(0x5d5433580010803278a,36,38),(0x554633b3795beb7a11e,36,39),(0x63e64999e9e5b6a5e02,36,41),(0x185b41cb496b6da3000,38,44),(0x2d0e217b68d9ed544b8,39,42),(0x213afdfa1475b4fcefd,39,46),(0x2b0d11e60546cc3b176,40,42),(0xbb885eab33d5aca9d9,40,46),(0x99f03af9bd69d23e22,41,46),(0xb3c0e2d0ff24d92e06,43,45),(0x2d06edb4120aad95336,43,46)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t5 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C01.N5

namespace W113Vega13.C01.N6
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6.length := ⟨by decide +kernel⟩
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3404943b36bcb90,0x1100100111200,[.raw 2 0x17df57f 8 0x12c020c04012a02]⟩,⟨2,0x105608be67af340,0x100100111200,[.raw 2 0x37df57f 8 0x12c02012a020c04]⟩,⟨2,0x6b2de192a5f110,0x1001010121100,[.raw 2 0x1f7775f 32 0x62b012602ac230a1a78183c0e02c50d012b78243c230221181d0a0e020d410f]⟩,⟨2,0x16545f93dd8e360,0x110010002111,[.raw 2 0x35f7fd5 8 0x12d020004012e02]⟩,⟨2,0x927457988a29a0,0x110010002110,[.raw 2 0x35f7fd7 8 0x12d02012e020004]⟩,⟨2,0x55129ec61f26c0,0x1001101112000,[.raw 2 0x1f5d5ff 8 0x12e02012d020004]⟩,⟨2,0x21901bdac63520,0x111001020011,[.raw 2 0x357dff5 52 0x42b01c3230220011e511d011c021a01160113290e020d01cd170a2c032b028e24782302193618021704150210020f1c0e019117]⟩,⟨2,0x21901bdac63520,0x110101020011,[.raw 2 0x35ddff5 32 0x12b78243c230221181d0a0e020d410f062b012602ac230a1a78183c0e02c50d]⟩]
def pts : List (ProductTerm t6.length) := [(0x41fc9e0b4cdd660,0,22),(0x37b2ecdf7e9c2e0,0,28),(0x39560fcc8c62f0,0,40),(0x824ad6f9a7f4818,10,46),(0x37d72b0ebf5fa340,12,12),(0x2901c918c954c510,12,35),(0x9cbb0ae048763a,12,43),(0x884ae0c43e2b3a2,12,44),(0x44e2850ff68ae0,14,18),(0x75c8d7ef9a7940,14,22),(0x102f536d05690a0,14,29),(0xb87981b48e900,14,39),(0x21e1087ac803306,14,44),(0x4ee27ffcea01fc0,14,45),(0x325b88e918eade,15,43),(0xd70e667cfd6f60,16,29),(0x3d305d28f1c0,16,43),(0x1ad9199855533ae,16,44),(0x8c4e4161854620,18,24),(0x14dc1b5ccdb1cc0,18,29),(0x7d5721abee16d10,18,42),(0x131801d651d09e,18,43),(0x4c457c8e45eb50,18,44),(0x1737e7941542560,19,29),(0x650403a7daa700,19,43),(0x2567657ee460d88,19,44),(0x4e311dfeddcea80,20,35),(0x20f98a855e5f810,20,42),(0x107a03625a02e0,21,22),(0x879296f8a280c90,21,34),(0x36d6080f44fbc8,21,46),(0xf916ae5a9f7220,22,25),(0x4c8f420be9e11a0,22,35),(0x8d8bc56176b6a10,22,36),(0x18e8ab090ff1d0,22,40),(0xa3763d88486770,22,42),(0x75ae35a37a858a0,22,45),(0xe202dce7b2c4c0,23,24),(0xb657ef34e4205f0,24,34),(0x190b3cdb3d7a480,24,36),(0xdd5fbc241f518,24,39),(0x129147454a01138,24,44),(0x33663f8923c97b8,24,45),(0x5823b43c4968,25,43),(0x699930280d95520,26,36),(0x7bd9c2239a8d60,27,27),(0x2b399ce1e826e50,27,36),(0x10a4d671f88ae80,27,45),(0x4a09fe9a39efa30,28,36),(0x4f715299132d40,29,29),(0x2b28030f9ec4a0,29,32),(0xa09e87a3d44f9e0,29,34),(0x20d572382bbce0,29,40),(0x1bd016be699aba8,29,44),(0x739de23bea27370,29,45),(0x6bfae904582c2c0,30,36),(0x348942f68f86e30,32,36),(0x2384ce821c5040,32,46),(0x46abe8cb0a0d330,33,34),(0x12d718a60a19070,33,45),(0x252074ab7643e0,34,41),(0x829564eb5f697b8,34,46),(0x43c83dd8be2c20,35,43),(0xff1f34011e7a90,36,41),(0x905fbbe1677f900,36,42),(0x7030b300e75960,36,43),(0x507d115601a73d8,36,44),(0xb520cbfed1f1488,36,45),(0x256f97a71c2ef0,37,43),(0x5d827dbd3af21d4,37,44),(0xce9e5418884ef4,38,46),(0xc261c686d08f10,39,42),(0x39a5175746f51,40,43),(0x22de5b1a539a8,43,43),(0xab64eb71ae5e1c,43,44),(0xa99dbd8319895c,43,45),(0x5d827dbd3af21d4,44,44),(0x8405cc3ad022775,44,45)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 1
def width : ℕ := 81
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
end W113Vega13.C01.N6

namespace W113Vega13.C01.N9
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9.length := ⟨by decide +kernel⟩
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2a5ba12ec3171be6af0,0x1100100111200,[.raw 2 0x17df57f 8 0x12c020c04012a02]⟩,⟨2,0x191648b7fc44a49a550,0x100102111000,[.raw 2 0x37df57f 8 0x12e02012a020c04]⟩,⟨2,0x1b948475a1627774728,0x1100102111000,[.raw 2 0x17df57f 8 0x12e020c04012a02]⟩,⟨2,0x12ce3c94a50fd8c18ec,0x100101211000,[.raw 2 0x37ddd7f 10 0x12e02012a0222020c06]⟩,⟨2,0xa5d33461a84a5de81c,0x100100121100,[.raw 2 0x37df75f 13 0x12c02012b192a0129320c1909]⟩,⟨2,0x1f17e8c3064a8bba860,0x100100111200,[.raw 2 0x37df57f 8 0x12c02012a020c04]⟩,⟨2,0xac8a28aff241909eec,0x1000110121100,[.raw 2 0x1fd775f 52 0xa2c032b028e24782302193618021704150210020f1c0e019117042b01c3230220011e511d011c021a01160113290e020d01cd17]⟩,⟨2,0x87e3b6f0994dd9d5b0,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12a0222020c06012e02]⟩,⟨2,0xb5da6158a8f70cd4fc,0x111001020011,[.raw 2 0x357dff5 52 0x42b01c3230220011e511d011c021a01160113290e020d01cd170a2c032b028e24782302193618021704150210020f1c0e019117]⟩,⟨2,0x8b184568f188a945b8,0x110101020011,[.raw 2 0x35ddff5 32 0x12b78243c230221181d0a0e020d410f062b012602ac230a1a78183c0e02c50d]⟩,⟨2,0x17f51552266004a2680,0x110010001112,[.raw 2 0x35f7f57 6 0x12f02012d02]⟩,⟨2,0x18bf86b6c7118cd2224,0x110010002111,[.raw 2 0x35f7fd5 11 0x12f02192d012b01271907]⟩]
def pts : List (ProductTerm t9.length) := [(0x14fb088b0ecc735d41d8,12,14),(0x309413c23583b98ef3c,12,16),(0x9ef50dfa326ffbee34c,13,36),(0x5803f5537bc2a8ac5e,13,43),(0xbb97f4c4588a7ced14,14,19),(0x37f14452f0747eece70,14,29),(0x71934f088757c63758,14,39),(0x5f5e8be3c218749d7c,14,43),(0x2f07c8728181c2d95bc,14,44),(0x41489a36b3770d877f2,14,47),(0x14816e8664381a885e0,15,44),(0x499a94e8ee617dadb4,16,19),(0x7410ab9168baa74074,16,29),(0xacf9e4a4159a764118,16,43),(0x3d0d1d99a863a954e1e,16,47),(0x878f10d9249956054,17,39),(0x76e91c4f83094e4604,17,43),(0x33d2005e84973d5888c,17,44),(0x22057e790dcf78f2c0,18,27),(0x39588a14335770521cc,18,37),(0x3b8bf97b87f2d906b40,18,44),(0x345a7d2f82ed26299d8,18,47),(0xadca762ecd24d99914,19,29),(0x3156a46eb72a9d9a00,19,43),(0x14816e8664381a885e0,19,44),(0x1654ba5c0a1787ac9e8,20,25),(0x19450d1148ef825609b4,20,34),(0x8bcdc96d1dcadb77f20,21,34),(0x2ee25ff4921f2506b8,21,36),(0x2a492b22a944049533c,22,36),(0x1512cb0fb2cd191fa68,22,37),(0x1a79a7564de8aca02c,22,40),(0x15f99e29c69c77abb6,22,43),(0x2a9352e65347ef426e0,23,34),(0x468adb2da4cb467090,24,24),(0x2bb8f72c81714fea930,24,27),(0xd9f5afcd88c737d488,24,42),(0x21a3eab8f2837e27378,24,44),(0x5e162c3a0cfe758baa0,24,46),(0x675c78267ec7411eb6,25,45),(0xce77c149a1a27a9ffb4,26,36),(0x40b58886f394bcff2e,26,43),(0x1f30bf5fb68f9efb380,27,27),(0x35f9fd6d7d05123262,27,39),(0x668ceb1a0a23389b2cc,27,47),(0x7c88c6a51c1c97d76f4,28,36),(0x3ed497850ce11dfa7e,28,43),(0x2e6a44d86a7926d699c,29,29),(0xadca762ecd24d99914,29,32),(0x107de7992be08465fdc,29,35),(0x1d4e6cd495dd87f9a4,29,39),(0x67c4841a275bc274c6,29,44),(0x7d670e3c0e3ec92a694,29,46),(0x842b9c55387ce016d50,29,47),(0xde1db37c3d6290de5b0,30,36),(0xbdeeb2dfd7672d88a8,31,47),(0xd26dd723adea25f37c0,32,36),(0x36df2f221e1e10464c,32,39),(0xf329fce7d72d3e3f74c,33,34),(0x2a17bc8e6d089b5f26,34,40),(0x805a0538c793d9e48c,34,41),(0x1c509e531dfb4d7b6a,35,43),(0xaf67d60dac72ef1982,36,38),(0x57d1a41ed4b6da1390,36,39),(0x42c722226509864f36,36,41),(0xcacdfb35a4231f16999,37,45),(0x745326454272ceee1,38,39),(0x365ecc91fcf40c80a,39,39),(0x6837c09df196632a46,39,42),(0x5ecc8de2e18aaa830,39,43),(0x54f41fa41b3d5388fa,39,45),(0xc8d01a9abc258ef23,39,46),(0x512bf8b93342943f96,40,42),(0x126884a8cc55fde035,40,43),(0x2bd1e033e0499b64a,41,43),(0xfbf145b2aef6530ca6,41,45),(0x16714967ecab0fcb978,43,44),(0xb8d573ced256d5f670,46,46),(0x7ee92522a02f1930be,47,47)]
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
theorem conclusion : AffineWireTree.Solves t9 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C01.N9

namespace W113Vega13.C01.N10
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10.length := ⟨by decide +kernel⟩
def p : Fin 10 → CachedRows.Data := ![⟨2,0xf075b473324af7c0,0x1100102111000,[.raw 2 0x17df57f 8 0x12e020c04012a02]⟩,⟨2,0xde9c25a6c451bf4c,0x1100100111200,[.raw 2 0x17df57f 8 0x12c020c04012a02]⟩,⟨2,0xb5fbf5432ad8c498,0x100100111200,[.raw 2 0x37df57f 23 0x12c020f2f052d012b142a2824061602150214120e2d13]⟩,⟨2,0x44646fc51006cd98,0x100102111000,[.raw 2 0x37df57f 23 0x12e020f2f052d012b142a2824061602150214120e2d13]⟩,⟨2,0x2402fa2222c1c7c,0x100100121100,[.raw 2 0x37df75f 23 0x12c020f2f052d012b142a2824061602150214120d2d13]⟩,⟨2,0xe32bbaa2a16a21c,0x100101211000,[.raw 2 0x37ddd7f 25 0x12e02142f012b142a32246422021d02180a160415140e3715]⟩,⟨2,0xda86d3cbb6108f8,0x1011012000111,[.raw 2 0x1d77fd5 23 0xf2f052d012b142a2824061602150214120e2d13012e02]⟩,⟨2,0x68ffc3bdeefe148c,0x110010201111,[.raw 2 0x35f7f55 21 0x52c012b3c236e22181f02160a0e020d3c11012f02]⟩,⟨2,0x822b1b19863c5c04,0x110012001111,[.raw 2 0x35f7f55 25 0x102b012806a0230a2102c01f0a1e0a1a01aa0e06b911012f02]⟩,⟨2,0x1e4c78487a8aea08,0x111001020011,[.raw 2 0x357dff5 52 0x42b01c3230220011e511d011c021a01160113290e020d01cd170a2c032b028e24782302193618021704150210020f1c0e019117]⟩]
def pts : List (ProductTerm t10.length) := [(0x6f8481a1a10ea20,7,24),(0x3de84312d1ee2698,10,39),(0x615e1a7e37455aa8,11,20),(0x23b5d8060a25eb938,11,22),(0x3be46fa0cf0551d10,11,29),(0xa4e8d63b5b0b4d890,11,44),(0x1aceae78af2a9579c,12,46),(0x1ef0dee464b573a40,13,36),(0x2cdeae509fec7e18,13,43),(0xc1e9963b13f5a420,14,14),(0x1869d2d092d1f5170,14,16),(0xc76d2c76a0b4e3d0,14,18),(0x59f541238b3f0ec8,14,27),(0x13b0dc87ee5a0f4f8,14,29),(0x6ed680e9c15ac00,14,39),(0x1a685fdd17d95478,14,43),(0x11c1e6ba7c3195fc,15,43),(0xf06be679c492a078,16,22),(0x2fbefdbd6d8fab8,16,29),(0x1c626f1f8a689c8d8,16,36),(0x3df603eb7c050dda,16,43),(0x243d65747b11adaa8,16,44),(0x151dfe58abb0e804,17,43),(0xe8cc2371dbe67a0,18,32),(0xe8e7c8333336b3e8,18,35),(0x13112c564821ddd28,18,37),(0x2358f2426e5de25a,18,43),(0x967799cab48ac010,18,46),(0x23dd7ee642c79e28,18,47),(0x898c2ef6114410c8,19,36),(0x57e9cb0a6bd7e600,20,25),(0x11c12f0f110484550,20,46),(0x4d44b0745194bb570,21,34),(0x2403bc1149a13f248,22,34),(0x1ecf10458b1307260,22,37),(0x2c99cbb1031f68,22,39),(0x4fb78ae47a5eb14,22,41),(0x35dd52e59072c5eb0,23,34),(0x46b60ddcd86a2bc8,24,31),(0x5f3cb1844c3bb3b60,24,34),(0x6710cf1e894b5ac,24,39),(0x8b65a20a09524a8,24,44),(0x135dbb30530288e44,24,46),(0x3ea3e9d537b392ab8,26,36),(0x16334e5d4c49eb5c,26,43),(0x2168e026efa4cc8b0,27,27),(0x6b131f4d080b070,27,39),(0x32bd6c457c7b5e4e,27,43),(0x8d09ed433d9d32f8,27,44),(0x3eb6cad13103b5b60,28,36),(0x27713dec59c54d76,28,43),(0x3b3415588978d870,29,29),(0x3fa1d70eaa0b1208,29,31),(0x9e9015e131767abc0,29,34),(0x11b6f85a8f93382,29,43),(0x53a3613938caf98,29,44),(0x29eae1be27b61803c,29,46),(0x3e00f61953c9fe6d0,30,36),(0xda86d3cbb6108f8,31,40),(0x23fef166a97795e20,32,36),(0xa115a86cf609840,32,39),(0x3d65fd22356d870b8,33,34),(0xda86d3cbb6108f8,34,40),(0xa59f933b8f7bb8,34,41),(0x8028c72d531efcbc,34,45),(0x5a4a29c7cb570b0c8,35,36),(0x28c38f6f830a168,36,39),(0x7961bf30cc949214,36,41),(0x2987dc3b4dc7811cc,36,44),(0x1bea451c6f6f09d8,39,42),(0x245e30f83bef5ac4,39,44),(0x7422094806e6b0c,39,47),(0x6d4369e5db0847c,40,42),(0x1c5c0c93aaab49,40,43),(0xe7750bfb54310,43,43),(0x5f2bae6d119c3981,43,44),(0x1c22536aab27640e,44,44),(0x4b238d5e9bf48a562,47,47)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t10 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C01.N10

namespace W113Vega13.C01.N12
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12.length := ⟨by decide +kernel⟩
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1e19f82ba64fb745b2298,0x1100100111200,[.raw 2 0x17df57f 8 0x12c020c04012a02]⟩,⟨2,0xc8a0f297b2f31cf003a0,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020604012e02]⟩,⟨2,0x10b9c75739ff16118b01c,0x1001100111200,[.raw 2 0x1f5f57f 15 0x192e192d192c012b0127190b012f02]⟩,⟨2,0x11152da1b921d43d3b4c0,0x110010201110,[.raw 2 0x35f7f57 13 0x192f012b012732221909012d02]⟩,⟨2,0x964ee4b43ce6867c30e4,0x100100111200,[.raw 2 0x37df57f 36 0x12c0203db2e03a92d222b03a92a1227012606d22414210a190a1701b41502de0e0ac619]⟩,⟨2,0x12ca341ef14ec89eba50,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12e02012c020604]⟩,⟨2,0xc8e3abb8b4ec8059ddf4,0x110012000111,[.raw 2 0x35f7fd5 11 0x12f02192d012b01271907]⟩,⟨2,0x324e4fc5e926ea504840,0x100100121100,[.raw 2 0x37df75f 38 0x12c0203db2e03a92d352b03a92a13291227012606d22414210a190a1701b41502de0d0ac61b]⟩,⟨2,0x1092010aef993ffc27eac,0x1001102111000,[.raw 2 0x1f5f57f 11 0x192d012b01271907012f02]⟩,⟨2,0x5ca7b8cbbe797cbcfd8,0x1001101210001,[.raw 2 0x1f5ddfd 13 0x12d02192f012b012732221909]⟩,⟨2,0x2c7e84d36b1da44d1950,0x1000110121100,[.raw 2 0x1fd775f 55 0x462f0a2c032b028e24782302195218021704150210020f018c0c01d719042b01c3230220011e511d011c021a01160113290e020d01cd17]⟩,⟨2,0x5df40c14b12dd148feb8,0x1011011020011,[.raw 2 0x1d75ff5 38 0x3db2e03a92d352b03a92a13291227012606d22414210a190a1701b41502de0d0ac61b012c02]⟩]
def pts : List (ProductTerm t12.length) := [(0x98532d53eca4cbd879e8,9,39),(0x120791c6098bff5542c88,11,14),(0x6ce7f18e6de120c714f08,11,29),(0x316dccd6a07a0fa2a3a48,12,14),(0x2a5de624d39e644f71918,12,19),(0x1418d8eb74d8c746bad0,13,43),(0x83a99cf3fac756005344,13,44),(0x230583dc0e7e2b4a66d48,14,16),(0xc6dbdcbab5bd7c2d94a,14,39),(0x494a9da71534f221c04,15,43),(0x73d5f6d185ea153e59d0,16,43),(0x124370ad18df554eed7ec,16,46),(0x1590a65e458e805959b20,17,35),(0x17735b7d45abe56029fa,17,39),(0x5b38e013a523b7e39b78,17,43),(0x19aa5f79228e3d6db81a8,17,44),(0xd370e5c70332146cfda0,18,32),(0xb7f3b1e58c5047d9eab0,18,37),(0x1e406e32b39396d9b8108,18,46),(0x7dc8e2da42a264d4ce78,19,35),(0x22e9af24cf740a5ab5bc,19,37),(0x51f51d460a8725c2e08c,19,43),(0x68bd0d6e6e5c1f102134,19,44),(0xb5605364705cb7357b20,20,25),(0xcb207c07f7984f99490dc,20,34),(0x263dfd01da291f873bad0,20,35),(0x4d073a05a7722d75bd9d4,20,36),(0x1ef49dbfefaa52c1cbb0,20,43),(0x3dac33f83647b57cefa04,21,34),(0xcd342499636b3548bc3c,21,36),(0x481ebc677a897d453178,21,39),(0x2ce4964070e1158ee0f0,21,43),(0xc6756d33a4fc621bd38,22,22),(0x114076d7d3b68e850184,22,40),(0xf4f3b82aba333144ee0,22,43),(0x34adde8c25d2420e933ec,23,34),(0x22f032bebf78f0dbb6dec,23,36),(0x5d9cb1c437c505db30b8,23,42),(0x2f3643e0446eb8ddf190,24,25),(0x30918bc8df6ed9f56250,24,35),(0x15aa5f06fd98f4ff5f414,24,44),(0xdf712db862e6a8aaf18,25,25),(0x4b24699750cb8df34fc0,25,29),(0xaef8095bbca603f3e22,25,39),(0x2c69c038dfc4b1542ef5c,25,45),(0x31a069ca7d0403bfc28cc,26,34),(0x2a8897e07c1e24db2f484,26,36),(0xbbd868c1e71753094a50,27,27),(0x14d6458288f59bb612858,27,34),(0xc0c977092e9f008195d8,27,36),(0x4ed35234c22e61e654650,28,36),(0x66f41c825c69b324e1b8,29,29),(0x4c75278a8dad6cd86f06,29,39),(0x10f76999a4f08d44dfa8,29,41),(0x302cf4070f50d1bafcb7c,29,44),(0x267057d772a45c10f0c00,29,47),(0x1372b7d6c56e9ad5d6cca8,30,36),(0x1c9ab5c87ac884c42af64,31,42),(0xa877dd676519b0016988,31,46),(0x1cd3f85ac68836fdfad4,32,43),(0x7ac91f3352eb5a2744a88,33,34),(0x13f602866d18acd2e898,33,43),(0x9de2929bce41dc80bc4a,34,38),(0xc2d6bc50f69e8065f61e,34,41),(0xabc0143fef2c98bc62ee,35,39),(0x7f2ec9770db3ebf72f22c,35,45),(0xd1bd4b84f4ba15d526af8,35,46),(0x691f9f99672f85b320b2,36,38),(0x2d3f647091787c02568a,36,41),(0x4872d7861398ddf462b,38,39),(0x1c16ee335a92b186d8cb,39,42),(0x726da95535f8b078164,39,45),(0x19fa565b72eeabbec42c,39,46),(0x427cc72549bf53b95a52,40,42),(0xa2170c2dd6b02c4f934,40,43),(0x2852cf912440b238078c,40,45),(0x74789e49cd74056430c,41,43),(0x6c5432565238fae5982,43,43),(0x3fa7e63c50f39ccf53ccc,44,44),(0xa63a3c220693fe58cdf84,45,45)]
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
theorem conclusion : AffineWireTree.Solves t12 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C01.N12

namespace W113Vega13.C01.N13
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13.length := ⟨by decide +kernel⟩
def p : Fin 13 → CachedRows.Data := ![⟨2,0xe20a3cc19861cc9d808,0x1102100111000,[.raw 2 0x17df57f 8 0x12f020b04012a02]⟩,⟨2,0x22521f16dfdd22f462c4,0x1002100111000,[.raw 2 0x1fdf57f 25 0x12f02052b01fa230220021e021c681b041a360e020d028913]⟩,⟨2,0x1fe525e18eba8640c03c,0x1100100111200,[.raw 2 0x17df57f 8 0x12c020c04012a02]⟩,⟨2,0x193ec97ac1eeed12935c,0x2001100111000,[.raw 2 0x3f5f57f 31 0x12f02072b05bc2402de230421021f0419021502120210040f01d80e02ed17]⟩,⟨2,0xdb5bc883e55b1fca16e,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12f02052c052a1e240a23021f041b020e020d1411]⟩,⟨2,0xd43a0565372020dad86,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020604012e02]⟩,⟨2,0x8d375f402a649dc9e6a,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12e02012c020604]⟩,⟨2,0xe47d79b3b80a07d428e,0x110011002111,[.raw 2 0x35f5fd5 25 0x102b012806a0230a2102c01f0a1e0a1a01aa0e06b911012f02]⟩,⟨2,0x196ad1ba0b34a417afe,0x110011020111,[.raw 2 0x35f5fd5 27 0x52e372c012b322a642432230220021f02190a0e160d3717012f02]⟩,⟨2,0xf5753a796eba402cdb6,0x1000110121100,[.raw 2 0x1fd775f 52 0xa2c032b028e24782302193618021704150210020f1c0e019117042b01c3230220011e511d011c021a01160113290e020d01cd17]⟩,⟨2,0x4765c39bc8a1de884fa,0x1011011000211,[.raw 2 0x1d75ff5 36 0x3db2e03a92d222b03a92a1227012606d22414210a190a1701b41502de0e0ac619012c02]⟩,⟨2,0xc5476c4e1c92e3d0ea8,0x1011011020011,[.raw 2 0x1d75ff5 38 0x3db2e03a92d352b03a92a13291227012606d22414210a190a1701b41502de0d0ac61b012c02]⟩,⟨2,0x55b1f27c26c64ac389a,0x111001020011,[.raw 2 0x357dff5 52 0x42b01c3230220011e511d011c021a01160113290e020d01cd170a2c032b028e24782302193618021704150210020f1c0e019117]⟩]
def pts : List (ProductTerm t13.length) := [(0xbbc738ff62a2ebace5c,11,13),(0x33b5628b08f16730a5ec,11,14),(0x719ca6a199b81092ed8,13,14),(0x36a1121ff3427c9395e8,13,35),(0x5af00528229d294bc3c,13,43),(0x713d4e3834dc9203ccc,13,44),(0x371627b1379555f3e6c8,14,14),(0x4a72c950145974fbd84,14,16),(0x813e3b574c653b6f45c,14,19),(0x952e233d9f6540f11198,14,35),(0x3d113e2e0b8d09bef82,14,43),(0xf4c485e38230dd6484e,14,44),(0x2a376b58cf3176cdcf4,15,43),(0x1368e0179f1360b8c2a8,16,26),(0x64238b953a19fd79086,16,43),(0x14f037007dad91edbc0,17,43),(0x663fa8e6e856afd0a9c,18,32),(0xbcb3da8b6c6fb9bb84,18,41),(0x73335ab81282081634c,18,43),(0x17e1b171c9bf961bde74,19,19),(0x2a5345ed58c696c6fe2,19,43),(0xeeccde5e4c8e32e23f0,20,25),(0x52e85fbf1991e4583ba,20,47),(0x37918eeeff632adf150,21,22),(0x29937fd74a4671d3d748,21,25),(0x5684901f98ab8b425f7c,21,35),(0x198f6ac13ce8cd43fd9c,22,22),(0x30464bb85d82648e260,22,25),(0x4fa9a26a14c216d99430,22,36),(0xf48ebbfaa895a299fa,22,41),(0x16fe6bf59795f6be998,22,45),(0x25f66768ff4b1f41c840,23,34),(0x16d0cb24c190d1a2890,23,43),(0x16bda57db02f911cf94,24,24),(0x7034b4c657aaa1572bc8,24,44),(0x3322e7c94e909d13dfc,25,25),(0x9f3b69d13e1b1726fa,25,38),(0x5fa224a608411a4918,25,39),(0x241f39ec778852aa5d6,25,40),(0x23ae210a435b048c362,25,43),(0x30575c98a9ba4f3b777c,26,34),(0x8021ca79172681e61000,26,36),(0x539698d1f4a00e481e,26,41),(0x115708e018e3b89f0eb0,26,47),(0x60be7786a9ffab4181c,27,27),(0x278692af9004e4c0f80,27,41),(0x1a6c3587373395a02b1e,27,44),(0x9c15a990587dca86d58,28,29),(0x96df3b7a7c0a928801cc,28,36),(0x106ab0dafd84e7dfc4e0,28,47),(0xe5f636d7573df8b7ae8,29,29),(0x1107ac19596d60b7172c,29,30),(0xca61ec3c7c8524716d0,29,32),(0xff4aff953250693b7290,30,36),(0x1f302553c63563bfdd36,30,46),(0xab3a5d89b267ac4248,31,31),(0x98baf6f84a79ac504fc,31,32),(0xae64a73a13cddbd71c0,31,36),(0x1b6668c10076448a8fe,31,41),(0x2883d7562183ac10284,32,39),(0x171ba4bb9e066bf008320,33,35),(0xe16bb0fc8607604856f0,33,36),(0x33f1ec6202f3f8ec550,33,43),(0x1f2875fb5c39adc525a,34,38),(0x4f80c19bced11c12e8c,34,40),(0xa031639f0ed45d14fe0,34,41),(0x156f4f609611c2da5ba8,35,38),(0x6e270b1caeca8bf8f18,35,39),(0x52c0529b2e798a92620,35,40),(0xdfe0d4f98a3fbc2250e,36,38),(0xbf5b714402611a828c2,36,40),(0x6ef018cb5d18994043c,36,43),(0x8227e6095f048cda8d9,38,47),(0x11504f8d0ce9e1e01b2,39,42),(0x6dfd99e61e68a938ec,39,45),(0x4664dd6013762edcc,40,40),(0xfb4eb4352157b044fe,40,42),(0x38e03d4aeda16d3c5d5,40,46),(0x1d0008e1536efaed2,43,43)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 2
def width : ℕ := 101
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
end W113Vega13.C01.N13

namespace W113Vega13.C01.N17
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17.length := ⟨by decide +kernel⟩
def p : Fin 14 → CachedRows.Data := ![⟨2,0x250cee8741124ff40b9322,0x1102100111000,[.raw 2 0x17df57f 6 0x12d02012a02]⟩,⟨2,0x7acf43156a5c71aae38e08,0x1100100111200,[.raw 2 0x17df57f 6 0x12f02012a02]⟩,⟨2,0x4c709c8f30943122611588,0x2100100111100,[.raw 2 0x37df55f 6 0x12f02012c02]⟩,⟨2,0x4c38e252e6daecfb614bee,0x1001200111000,[.raw 2 0x1f7f57f 23 0x12e02012b6e2437230121011f171b0119010f0b0e3c13]⟩,⟨2,0x3005b773a7d3dab963b774,0x2001100111000,[.raw 2 0x3f5f57f 33 0x12e02192f1f2b0128189c240c8e2314210a1f14190a150a100a0f07c00e0cd919]⟩,⟨2,0xc6ba1358668224976e8778,0x1002100111000,[.raw 2 0x1fdf57f 25 0x12e02052b01fa230220021e021c681b041a360e020d028913]⟩,⟨2,0x2c0725163b4a82c88ac96c,0x1001010121100,[.raw 2 0x1f7775f 32 0x62b012602ac230a1a78183c0e02c50d012b78243c230221181d0a0e020d410f]⟩,⟨2,0x145aeb5fa8843f0848dcac,0x11011000211,[.raw 2 0x3d75ff5 6 0x12a02012f02]⟩,⟨2,0x1fa84b5ef24441d1918c26,0x2110011000111,[.raw 2 0x35f5fd5 33 0x192f1f2b0128189c240c8e2314210a1f14190a150a100a0f07c00e0cd919012e02]⟩,⟨2,0x54354ffe9b89b6a803841c,0x110011002111,[.raw 2 0x35f5fd5 25 0x102b012806a0230a2102c01f0a1e0a1a01aa0e06b911012e02]⟩,⟨2,0x28fbe5245e589476f8f422,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12c02012f02]⟩,⟨2,0x1bfe862924e7b297aef040,0x1000110121100,[.raw 2 0x1fd775f 49 0x52f022b01be245a23021f021928180215020f120e6915042b01c3230220011e511d011c021a01160113290e020d01cd17]⟩,⟨2,0x19003e80ba97acba90b32a,0x11011020011,[.raw 2 0x3d75ff5 11 0x12b192a01291907012f02]⟩,⟨2,0x8b763c67917ca820b9c90,0x110101020011,[.raw 2 0x35ddff5 32 0x12b78243c230221181d0a0e020d410f062b012602ac230a1a78183c0e02c50d]⟩]
def pts : List (ProductTerm t17.length) := [(0x5ac255b7d46e2ea885b58,0,39),(0x4fb10ca5d6ed625f2db8e,0,41),(0x168a1fce4df7526f0c69f4,13,14),(0xcaede4cbc7b23fd09be6a,13,43),(0x127313aaed477b6a638db00,14,14),(0x7c79e7007ff8d1e5545d4,14,16),(0x57c2222cde6f628cc0ad6b8,14,35),(0x18dbb267092b560c690de4,14,43),(0x35cd17d9623ac4b154ebb8,14,47),(0xe931467f292a98f3f3cb2,15,43),(0x209fd8f530957918db99a4,16,26),(0x274941ef8361a3344c3520,16,33),(0x1f72fdff792218c22c1548,16,43),(0x383ec6526bdc74d78d47a,17,43),(0xb9f924108138272157dde,17,47),(0xb584ab6fa8dc5d510b6b0,18,18),(0x17272913cfbad94f0d04c0,18,19),(0x5e0386a4aaf9ff8b009aa8,18,21),(0x2408fec4db4f2099a912fe,18,43),(0x2cb495480bb77dc5ca97d8,19,19),(0x377ec7e51a516332441f38,19,32),(0x2b315b45bcca10e4fd0088,19,33),(0x50a0e7a67a9deb354066a,19,41),(0xc3dee89860a7f14197364,19,43),(0x241ce8b04fc013194f53470,20,35),(0x39dedf5702ce38b431932,20,43),(0xeee1fdd84593194ddabd8,21,25),(0x30d2368060037cd5ec32b0c,21,35),(0xe0ae349ada0683b7ebb28,21,39),(0x1432691c987580697d307a,21,43),(0x37fc94b8f18e70f9d55c016,21,44),(0x379e1bca9f1df4a7dee724,22,25),(0x4e357c35837c375910e880c,22,36),(0x15d0a937320d573820a9a,22,40),(0x1afe45c62867efeb21044a,22,44),(0xabe09f7a5b6c44688ec194,23,34),(0x23916054a4305bc325710c,23,35),(0x64a2fd195f8fc8a16970a,23,43),(0x50edf9f4d09e26e51f1424,24,24),(0x44a07c9233bcf967ba0,24,30),(0xaca329d0e99e56c798760,25,25),(0xae8fbf00e8a36ed64f14,25,39),(0x46cb1eed6e31f468f5b1bc8,26,34),(0x1b8ebbbd4e7d8ac51e3fa2c,26,36),(0x183389b9e999ceb60962fc,27,27),(0x19b2747f14dd1b76178c58c,27,34),(0x8570f5b88499aef2812dec,28,36),(0x2b327e2a4ec09f24a22c58,29,29),(0x17a1f8c452758a1be6d064,29,30),(0x4283b1e630b5b16b49094c,29,31),(0x2d2baa897737b60409670,29,39),(0x50e077685546ee4cc9e0a,29,40),(0x6ebe8284fff3003443006,29,41),(0x3f656bbb3d248680c5e4a08,30,36),(0xebfb22e14028b10bc835f0,30,42),(0x9cbcd0ffde8b630494ee8,31,32),(0x3bf9f64266104eb7d4532,31,41),(0x1a8f734f849b544e4fe49c,32,33),(0x1a107bbf0fe803637c45e,32,39),(0x5c4350d1e29a824f27c106,32,44),(0x4f9c8e60d624cbe543db194,33,35),(0x36fc30c0846d29df42fba20,33,36),(0x7d09ebe9964d2ffbbd752,33,43),(0x6f3fcb4ae37f5ad2e6c8fa,34,38),(0x47e344e048230c6640118,34,39),(0x25bbee9b6959344ec4503a,34,41),(0x26fa7066bc66479f5a238,35,38),(0x443cf821b836a3409ff200,35,40),(0xd670bceba83a916345926,36,38),(0x6849aa12e575dca1026154,36,40),(0xe41b4d45038899628b99c,38,46),(0xb468a9f21f9c9699de0b7,39,46),(0x1db409a4548ac1a60eaa80,39,47),(0xb3a15a0818c07eb17d21a,40,44),(0x83e311d07ee308fbda156,40,46),(0xbec528e7a9e9a93be9090,41,42),(0x24aa6521ec5c7ec8d4055,43,43),(0x42e9a6420a31216d7cf612,43,44)]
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
theorem conclusion : AffineWireTree.Solves t17 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C01.N17

namespace W113Vega13.C01.N18
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t18.length := ⟨by decide +kernel⟩
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1315b815e7b183920ae6,0x1001010121100,[.raw 2 0x1f7775f 32 0x62b012602ac230a1a78183c0e02c50d012b78243c230221181d0a0e020d410f]⟩,⟨2,0x6438faa6576e18f5d4a,0x1102100111000,[.raw 2 0x17df57f 6 0x12d02012a02]⟩,⟨2,0x40440fcfa05cbe151610,0x1100120111100,[.raw 2 0x17df55f 31 0x32b02b624019623021f021a02193e180211040f1e0e02c00b01a517012f02]⟩,⟨2,0x1207265f8694cd6752fa,0x1001200111000,[.raw 2 0x1f7f57f 23 0x12e02012b6e2437230121011f171b0119010f0b0e3c13]⟩,⟨2,0x233599dff67aae09758,0x1001100112000,[.raw 2 0x1f5f5ff 25 0x12e02102b012806a0230a2102c01f0a1e0a1a01aa0e06b911]⟩,⟨2,0x3e420d6cb65e0500d732,0x2001100111000,[.raw 2 0x3f5f57f 31 0x12e02072b05bc2402de230421021f0419021502120210040f01d80e02ed17]⟩,⟨2,0x5fdf92a585325f9a65bc,0x1002100111000,[.raw 2 0x1fdf57f 25 0x12e02052b01fa230220021e021c681b041a360e020d028913]⟩,⟨2,0x5be7322ed1e1bb72ff2,0x12011000011,[.raw 2 0x3df5ff5 8 0x12f02012d020204]⟩,⟨2,0x1ad1287e0c65ccb89838,0x11012000011,[.raw 2 0x3d77ff5 28 0x12f02032b02ac24018c230420021a021902123c110210200e019b15]⟩,⟨2,0x45e7a6fc38a61aa81c44,0x1000120111100,[.raw 2 0x1fdf55f 30 0x22b01c8245f23011f011a0119281801150111020f130e6917012f020b04]⟩,⟨2,0x174508a7e2445198ae52,0x12011000111,[.raw 2 0x3df5fd5 6 0x12a02012d02]⟩,⟨2,0x4ef34ef7e426bb8e63a,0x110101020011,[.raw 2 0x35ddff5 32 0x12b78243c230221181d0a0e020d410f062b012602ac230a1a78183c0e02c50d]⟩,⟨2,0xd6bc4f065945f57f684,0x110011200111,[.raw 2 0x35f5fd5 24 0x12b6e2401af230121011f171b0119010f0b0e3c13012e02]⟩,⟨2,0x7983d0986c6fbfe0a22,0x110211000111,[.raw 2 0x35f5fd5 23 0x12b6e2437230121011f171b0119010f0b0e3c13012e02]⟩,⟨2,0x1b4e24259ca1ba10b912,0x110121000011,[.raw 2 0x35ddff5 23 0x12f0224020b06062b012602ac230a1a78183c0e02c50d]⟩,⟨2,0x1d2c348cd84dd16d6b52,0x11010200011,[.raw 2 0x3d77ff5 30 0x12f022204032b02ac24018c230420021a021902123c110210200e019b15]⟩,⟨2,0x1b63fb5a354eef04abbc,0x21010100011,[.raw 2 0x3f777f5 26 0x12f02220401962e062b012602ac240a213c20780e320c01af11]⟩]
def pts : List (ProductTerm t18.length) := [(0x48e097a9bee8ad20f98,0,41),(0x2759d5b2505d4135c8be,2,39),(0x56c23178516a4e1d4be8,12,22),(0x11c7979a6d0fbb0012f0,12,43),(0x437ed87c31b98834af64,13,14),(0x102993f716906a643a838,13,35),(0xce5516e4488403da6e04,14,14),(0x520a792fb60d5e9b9ac,14,16),(0x4d6a542d6aab7112b7c,14,32),(0x35275c424be47743bb040,14,35),(0xea968d6583ab59102,14,40),(0x10055c67be3d1c3c74ec,14,43),(0xb00c015fd065662f4b8,14,45),(0x74f44a90bad07554480,15,33),(0x107b2361a4e6c2513a9c,15,43),(0xc256e9c4a7c1cdad44,16,33),(0x21a76e6aa43d62e0c3c,16,36),(0xa40160f35dea1ecc5ea,16,43),(0x2d9008eae5891409f98c,17,19),(0x15e1380580c2273d7e3c,18,19),(0x18c89646a6d8e78bd24,18,25),(0x84bd52c96a1e0ec09f6,18,43),(0x74f44a90bad07554480,19,19),(0x51718411d6c83b1a1c,19,25),(0x15e1380580c2273d7e3c,19,30),(0x7a0b62d1d83cf905e9c,19,32),(0x3685043b4547c75f5c4,19,41),(0x10d4ac838666357d5dc6,19,43),(0x12594620a295ffc929a44,20,35),(0x1874ecc4493aa9caab0,20,36),(0x21c9d7e0cfabeaea5024,21,21),(0x10ab1acba07fbbeeb5c2c,21,35),(0x8105676dcc07a2112f4,21,43),(0x7726d6da6af104e89ec8,21,44),(0x59f244a7889163b3ea6,21,46),(0x124617683da0f675bce4,22,25),(0xae7503b77b557775d4ac,22,35),(0x2bbf3faee7cfeaf1ab9b0,22,36),(0x58beb7c4a4c9bcdc64,22,41),(0x5ed531de3bcdc09039a,22,43),(0x680d23b6a984932a993a,22,44),(0x27c4a86427efbdd820a,23,43),(0x2daf5ef1f8d7d5d8d370,24,24),(0x27a756d7715b0c12ea,25,39),(0x10f41a90e833914eaac,25,43),(0x68f48a806f1e472630a8,25,46),(0x2807b174154e4cb7aa2f0,26,34),(0xa4f3f5af9f077a9c38bc,26,36),(0x20a2c5d2d41467eccca54,27,34),(0x25a7b18d31008bd0ed0,29,29),(0xe9351885961bc39cb8,29,39),(0x105b44dceb94b072ad4,29,41),(0x398b1ae532f002aa8f90,31,34),(0x13dd618b0f8c538e8ccc,33,34),(0x172e71e7e6198b5133a38,33,35),(0x3be63b628d90938eaadc0,33,36),(0x98febc2314bb74d5c8,33,41),(0x6613d040ca5ce78abb8,33,43),(0x22e01a9349c90fb871c6,34,38),(0x213197401fc77a9af886,34,41),(0x138d2ea9a5ecfa0ff018,35,39),(0x2ea1cd53c27f4de8c486,35,40),(0x42533112eabb17e99a12,36,38),(0x25be02661007990e7e94,36,39),(0x218cf316f261ce50b47a,36,40),(0x322613ee146864a309ae,36,41),(0xd643103e41e38ea7fff,38,46),(0xd7302a6fdb4b785eba,41,46),(0x1826bd7dcc37c3a098a,43,43),(0x1eec6fbce696558f04e9,43,44),(0x2f857b2a0d2699a66941,44,44),(0x1450b2fec1e61a96336cf,47,47)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 2
def width : ℕ := 103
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
end W113Vega13.C01.N18

namespace W113Vega13.C01.N22
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t22.length := ⟨by decide +kernel⟩
def p : Fin 20 → CachedRows.Data := ![⟨2,0x18d0fdbd1f91af6f246f0c,0x1101001010021,[.raw 2 0x177ddfd 17 0x12f020c04012b192a012732243222190b]⟩,⟨2,0x1f196185c491ff99e143e4,0x1102100111000,[.raw 2 0x17df57f 6 0x12d02012a02]⟩,⟨2,0x2d562ef2593c8258566750,0x101001010021,[.raw 2 0x377ddfd 25 0x12f02052b01fa24042102190217341536143610020f028913]⟩,⟨2,0x291fa34edc7514f859ca7e,0x111001020011,[.raw 2 0x357dff5 40 0x52f012b32230220161d02160a0e020d3c110530192e012b6e243223021920180211020f280c5515]⟩,⟨2,0x4d251bfb71e436a79dc20,0x12011000111,[.raw 2 0x3df5fd5 6 0x12a02012d02]⟩,⟨2,0x2032145da1e7bb1a3d73e,0x110101020011,[.raw 2 0x35ddff5 32 0x530052f1e240a230220061d020d140f062b012602ac230a1a78183c0e02c50d]⟩,⟨2,0x32b7f874de185ebf0a9918,0x110021000111,[.raw 2 0x35fdfd5 26 0x12e023231192f4b2c032b012902271925322401962232187d15]⟩,⟨2,0x15c78156f38cdc3038341a,0x100100111102,[.raw 2 0x37df55f 10 0x1310222020206012c02]⟩,⟨2,0x7b6b0b106a52ae4e2b0a0,0x1010110121100,[.raw 2 0x1dd775f 23 0x1930012b012932240a2014180a150a0f320a4b13012f02]⟩,⟨2,0x14870caf517ba358fa3384,0x1011011000021,[.raw 2 0x1d75ffd 17 0x12c02192f012b0127322432223202190d]⟩,⟨2,0x159caf8b33413ffc2f8d6e,0x1100100111002,[.raw 2 0x17df57f 10 0x1310222020c06012a02]⟩,⟨2,0x964ddef8b1df1dd364b7a,0x1001010121100,[.raw 2 0x1f7775f 32 0x62b012602ac230a1a78183c0e02c50d0530052f1e240a230220061d020d140f]⟩,⟨2,0x11bef02658d18572b92cb6,0x10110121100,[.raw 2 0x3dd775f 17 0x12b192a012632243222190b012f020c04]⟩,⟨2,0x3569701f59e7f54ca4da6,0x100101012001,[.raw 2 0x37dddfd 26 0x131020b2b012704a6230a200a1a0a1601e6146e0e0a0d04d813]⟩,⟨2,0x2539f73258c61ea4a53b5a,0x100101011002,[.raw 2 0x37ddd7f 17 0x1310205301422021d02180415020e0f0d]⟩,⟨2,0xd7f71fa130eded9ec94d8,0x1100101011002,[.raw 2 0x17ddd7f 10 0x131020c04012a022204]⟩,⟨2,0x1948398a45740c100c6458,0x1010110101120,[.raw 2 0x1dd775f 25 0x52b01fa24042102190217341536143610020f028913012f02]⟩,⟨2,0xdb0cb03f324a3895548ea,0x1001120111000,[.raw 2 0x1f5f57f 26 0x3231192f4b2c032b012902271925322401962232187d15012e02]⟩,⟨2,0x1472259cc07e81055092b4,0x10011002111,[.raw 2 0x3df5fd5 19 0x19311930012b322a012732243223320f012d02]⟩,⟨2,0xcc47a647ecfb37a43ec76,0x1011010100021,[.raw 2 0x1d777fd 17 0x12c022204192f012b012732243202190b]⟩]
def pts : List (ProductTerm t22.length) := [(0xfbb915d9e283bf8f89436,2,39),(0x80a23379f7ac50a467f0c,14,25),(0x1cddbf0046a9e84ef7536,14,41),(0x10da2782a2673b730b54da,14,43),(0x13717979f9113fcee9bb682,14,46),(0x50d7652a0ea578fa74b24,15,32),(0x1339b3a0511692d2827e348,15,34),(0x425748f780882b0486556c,15,46),(0xba9378e4d859a9996c608,16,32),(0x26d8c148e1aa4e7e8c70a,16,46),(0xa561b5fda81108a0145074,16,48),(0x1619caea14a255109a23b36,16,49),(0x237de04cb1a30ae572596c,17,17),(0xc18ce31788b5efea664a9c,17,36),(0x158448b6524dbc87b595d8,18,35),(0x6cbd4e1ee2a441068138e,18,43),(0x109a9fdac3731dd83dbb28,19,35),(0x5e7fa673455ee51b6df1e0,19,47),(0x136f4d38515567c344ca1fc,21,35),(0x1193a407ee19d788d92ac,21,40),(0xbd7cb22802a6d095e79ec8,21,44),(0x137d81524a2aa96133c82a,21,47),(0x1b82e843a47e24826b897c,22,24),(0xb07edd14cf61c77e944df8,22,36),(0xa9fcfc5957919530ed4d14,23,34),(0x7969a278e4342c8d672c8c,23,49),(0x36f223c659c08451671080,24,24),(0x1245aa28c8032eb1771d4,25,34),(0x10be0701bfeed9166fd3b8c,26,34),(0x23d76697d83ed8103cbc90,27,32),(0x15beb220d89c75bbdf0488,27,36),(0x16333136e0a4248eaaac6,27,43),(0x19e6bc9a28bd5c5c38b89ec,28,36),(0x13cc7039b7d4276192e3e,28,43),(0x2a0bfee0f42bd34202bb24,29,32),(0x3ebe73f0322903bef3ca4,29,39),(0x3d2b5c17176d5850ce53de,29,42),(0x420b31fdd9228ac5f190,29,43),(0x9173a9186dbef38bfd1dc2,29,44),(0x2031071b2392e573ca7164,29,47),(0x20d26d3f3ea507600ba26c,30,32),(0xd593f433ef6119b019300,30,34),(0x1e4e37f7d6ed5580ad0aa8,31,32),(0x71732391cb7f708ebe53a0,31,34),(0x2cbed91079646db144b764,31,36),(0x81122613576ad7afe0ec8,32,32),(0x10684121f4305866df19728,33,34),(0x4e7466620ccb0765d3fa2,33,43),(0x7de449cbdc75e8ff54e838,33,47),(0x72fa7cba801d0405e5f506,33,49),(0x10170bcedcdfa0f7f1751a,34,38),(0x3b76b9df4270df737b446c,34,39),(0x16e869098d8f5ac5824372,34,41),(0x2975e631475135339200a6,36,39),(0x6c91f9fecda89bb72f4552,37,42),(0x1862bff28ed9adb52563b,38,42),(0x1ea9d5ec9c5bb7cea7c5,38,43),(0xdabf2ba9a5325a733866,39,39),(0x1d12e0b9a3cc55da1834,39,43),(0x797faf1ef2b9cd00ada2f,39,47),(0xf681a0c3ae8edc04289e2,39,48),(0x3e279ba7cf76e3fdad81,40,42),(0xbe76ca5d1d3c812356b7,40,43),(0x386ee4173df0bae5dbfee,40,49),(0x6b9e497b2f37e0ed3f2c4,41,47),(0x38560f48c12a9c6ee1fff,41,48),(0xed5e0cb9474082d67c0a9,41,49),(0xa5e9be31883d210524e4,43,43),(0xe76841f7f6d9b2dffc93,43,44),(0x10d80f488d086f90c6667,43,49),(0xe291469a35b5b48644103,44,47),(0x65a624437a1c659c6b8436,47,48)]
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
theorem conclusion : AffineWireTree.Solves t22 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C01.N22

namespace W113Vega13.C01.N25
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t25.length := ⟨by decide +kernel⟩
def p : Fin 11 → CachedRows.Data := ![⟨2,0xd909db7a91a873fecad740,0x210011000111,[.raw 2 0x3df5fd5 6 0x12e02012d02]⟩,⟨2,0xf69f174c3608dc57902cb8,0x1010010001120,[.raw 2 0x1df7f5f 21 0x133020a2f052a0a240a22021e021c021804130f11]⟩,⟨2,0x194c29db29155d99efce6a,0x12011000111,[.raw 2 0x3df5fd5 6 0x12a02012d02]⟩,⟨2,0x80fdf753d1290851a62278,0x1102100111000,[.raw 2 0x17df57f 6 0x12d02012a02]⟩,⟨2,0x24ce00e135d9b2e0eb372e,0x1001010121100,[.raw 2 0x1f7775f 41 0x62b012602ac230a1a78183c0e02c50d19331932643001962f0429012802de24322332203c1d029315]⟩,⟨2,0x58eb0841d2d849e19877c2,0x1011010000121,[.raw 2 0x1d77fdd 28 0x13202642f032b032701c824322332220a200a1e0a190a140a126417]⟩,⟨2,0xd5dacb4b5abccf283ac60,0x1000110121100,[.raw 2 0x1fd775f 40 0x530192e012b6e243223021920180211020f280c5515052f012b32230220161d02160a0e020d3c11]⟩,⟨2,0x6473c6ebf52cc429a735f6,0x1101001010021,[.raw 2 0x177ddfd 17 0x12f020c04012b192a012732243222190b]⟩,⟨2,0xbe0eac6dfe61e03a0f9e4,0x110101020011,[.raw 2 0x35ddff5 41 0x19331932643001962f0429012802de24322332203c1d029315062b012602ac230a1a78183c0e02c50d]⟩,⟨2,0x2a8104debc321fe2201e24,0x111001020011,[.raw 2 0x357dff5 40 0x52f012b32230220161d02160a0e020d3c110530192e012b6e243223021920180211020f280c5515]⟩,⟨2,0xde0bce8825620bbf24e6c,0x1010110121100,[.raw 2 0x1dd775f 29 0x32323230042b03290128019624282028181e150a141e0f01c817012f02]⟩]
def pts : List (ProductTerm t25.length) := [(0x2ec6d16d99cf56c651225e,0,40),(0x24e38bf61382a4469cbbec,0,41),(0x396c7c31b1083107d0ad28,12,43),(0x1ef5fbcb90d3fabfcd52d0,14,43),(0x37c323f60531616bb4b14,14,47),(0x721f734a932e5c06fc46d0,14,51),(0x9e7188250320213563ec50,15,24),(0x22b185272243d05f2f9a304,15,34),(0x1c07f249f3a80df0834eef8,15,46),(0xfea4241baccfe82f772d70,15,47),(0x127cf8c301065b0b3eaaa4,17,17),(0x14a237040c23e6d5dda4e0,17,19),(0x1585d35e55d907e68c68e4,17,25),(0x5e9caf9b232c19279d3ca,17,45),(0x187e8339b2cb67849007a64,17,47),(0x9867c932deab69bfe9dda6,17,51),(0x54cc3e323494dc27e711bc,18,25),(0x408d8362e025ef5e214ad0c,18,36),(0x6ed3b25b14b82a2379290c,18,37),(0x3ff45f04214e7fac9ae56,18,39),(0x7ff68236143817cb57ad2,18,43),(0x299547a8ec21d0f46ab3d52,18,45),(0x12cb70f7d91f6fd6b395a86,18,51),(0x4e864d4948503e5311cbe2,19,47),(0x6413db01650bed076120c4,20,34),(0xfd416e2b10f04967ca067c,20,35),(0x70fd8df042fbc4a20aa43c,21,25),(0x10ebdea412c1c5a309e016c,21,35),(0x38973d99d525b4fd9f9f8,21,39),(0x5cefbef449a958fcbbc44,21,43),(0x1e75574a06f05ec0d8e9ba,21,47),(0x5719b0c410ad9b67613a04,22,37),(0xb65274e61ff7e3aab3a59c,23,35),(0x322f1deafd51431b29d300,24,24),(0x20b09ace76cb69ac43a5fc,24,32),(0x6de0da24b8d0549bd2ddec,24,49),(0xc4139cca0a5e6a778e0d26,24,50),(0x29abfdcda5832213d2a740,25,32),(0x180790da28b869be9d133cc,25,50),(0x1b48e31d966dde002d29044,26,36),(0xf1d5939dfe6ddae9142f10,26,51),(0x4cc32449d434d29e0b4710,27,46),(0x5055dbfc5ea45fb8eed1f0,28,32),(0xfab2e980dbab89d0cf4c8,28,36),(0x2514bee1af84ae15898132,28,37),(0x13a011a94fab4fb28612ea2,28,44),(0x6c3e00c2d53e956f3d39f8,29,32),(0xb189f2d657740974566794,29,42),(0x1ec0f3bbcdfb6697f6a88c,30,32),(0xbd9b7d0879df55fea9c824,30,50),(0x1fa9caed4cb33038399f04c,31,34),(0x1185c484acb2ebf73530b8,31,40),(0x419a2b11d3cce817bcd992,31,46),(0x263020698be6f4305e46e94,31,51),(0x2cb4d868fa55ceef206580,32,32),(0x156c640ba06581d14b2b88,32,39),(0x114df230df1e2f9bb56108,32,42),(0x11b4c5ba2de8c8aabe9caa,32,43),(0x3b35e9225292891adf97ad8,33,34),(0x31019d89fb415e9a8f4c364,33,36),(0xf6b3fa5e9527875cae7550,33,47),(0x1e2cd2cc00fdbb5e393f4e,34,38),(0x15807f298ffc447f47e33c,34,40),(0x486af618481a27a93cb5d2,34,41),(0x26324ad480d94814ab8640,35,40),(0x4ffa4cbb2b232738016288,36,38),(0x56d0e201cbf8d09d05d794,36,39),(0x36b909ac5d3c68452a0052,36,40),(0x754f619557e72b325d050e,36,41),(0xda732172212f060f417c,36,43),(0x22498a295b604c76806e55,39,50),(0x10ad147b33b2184dbbc54f,39,51),(0x1c85c3812ca3d273274456,40,42),(0x208264d6ddce6cfe480f6,40,43),(0x37a12a287104f2483d892b,41,42),(0x57e8523d7ad59169fa7fc9,41,47),(0xd457756b668f13982220a0,42,42),(0x1ab5ec0c0c948744c8cb7,43,43),(0x1db38c34cea46e60867f03,43,48),(0x685994cd3c8d88d1e6ce2,43,50),(0xde1be33a5d169db48374ac,46,46)]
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
theorem conclusion : AffineWireTree.Solves t25 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C01.N25

namespace W113Vega13.C01.N26
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t26.length := ⟨by decide +kernel⟩
def p : Fin 16 → CachedRows.Data := ![⟨2,0x42f5ace08639d4bfb440,0x1102100111000,[.raw 2 0x17df57f 6 0x12d02012a02]⟩,⟨2,0x25f8dd090fc4fbc863c2,0x1201100111000,[.raw 2 0x1f5f57f 6 0x12d02012e02]⟩,⟨2,0x548955db5d3fe5623cfc,0x102101111000,[.raw 2 0x37dd57f 11 0x1933012b01271907013202]⟩,⟨2,0x8173cccb4dbcd3feab26,0x210011000111,[.raw 2 0x3df5fd5 6 0x12e02012d02]⟩,⟨2,0x121496c927cb2273a71c,0x1010010002111,[.raw 2 0x1df7fd5 11 0x130021933012b01271907]⟩,⟨2,0x2bc755c7ab09049c90a,0x1010010001112,[.raw 2 0x1df7f57 6 0x13002013302]⟩,⟨2,0x5f1ba14b5c4d4d6789ec,0x1012010000111,[.raw 2 0x1df7fd5 11 0x132021933012b01271907]⟩,⟨2,0x63592626bf78e73b47ae,0x1010010201110,[.raw 2 0x1df7f57 17 0x19311930012b012732243223320d013302]⟩,⟨2,0x220cc17c2ac846e1783c,0x1001010121100,[.raw 2 0x1f7775f 32 0x62b012602ac230a1a78183c0e02c50d0530052f1e240a230220061d020d140f]⟩,⟨2,0x242476dd9afd9b105ec0,0x101101210001,[.raw 2 0x375ddfd 17 0x1330219311930012b012732243223320d]⟩,⟨2,0x6dddd031da4f91b05abe,0x1101001010021,[.raw 2 0x177ddfd 17 0x12f020c04012b192a012732243222190b]⟩,⟨2,0x4d431c9f28923a45dc6,0x111001020011,[.raw 2 0x357dff5 40 0x52f012b32230220161d02160a0e020d3c110530192e012b6e243223021920180211020f280c5515]⟩,⟨2,0x1cf133038f49adef162,0x1011010000121,[.raw 2 0x1d77fdd 27 0x13202643302ac2f112b0c2706a024039023321e2814321303a913]⟩,⟨2,0x1dea8d1fd0fc5a60e474,0x101001020011,[.raw 2 0x377dff5 29 0x12f0232323230042b03290128019624282028181e150a141e0f01c817]⟩,⟨2,0x1cea01eada413c776ab4,0x101001010021,[.raw 2 0x377ddfd 25 0x12f02052b01fa24042102190217341536143610020f028913]⟩,⟨2,0x23516b642107e051b506,0x100100111120,[.raw 2 0x37df55f 17 0x192f012b0127322432223202190d012c02]⟩]
def pts : List (ProductTerm t26.length) := [(0x2b1fec28f781f7b595f2,0,40),(0x47c5782ae4dab3fc5ff8,13,36),(0x527352dcf0ee120f68c,13,43),(0x1bfb6484260b081467348,14,36),(0x2d7bd6682e675ea204d8,14,43),(0x1b150c69a1bb10822f716,14,46),(0xdab5436a190ca0d4b274,14,50),(0x16449803fb867d9543f4,15,24),(0x2913f303af2f0b85d602c,15,36),(0xd01998872b4f029b4ac,15,43),(0xa2b280305f5be77cb9e4,15,46),(0xead979372897e219c04a,15,47),(0x2800d134caf1a39447e0,15,48),(0x3662fb21fb910a7e5d4,15,50),(0x1081a321341bf15acf3a4,16,34),(0x1cc295aa88941ad78d8,16,36),(0x18bd4530bb2a29532f50,17,24),(0x1b2bfcc454fa83b0175d0,17,45),(0x14f8e56b1e213f93dfd0c,17,47),(0x2d32f83cb2e7ab201676,17,49),(0x526b6bd04238a56af030,18,25),(0x1529c20f1a916b149406c,18,36),(0x795dd00ad8d36d88222,18,45),(0xa54aa39a10bf235ac14a,19,47),(0x11fa381df358f8f0f4280,20,35),(0x12f407db491bd00e7bdc2,21,49),(0x4c6d6df717b0371b9f36,21,50),(0x622e127fdd8dbc6ba7fc,22,34),(0x6c4d40e832a3677216c,22,43),(0x8f6f1e7075ab6c17bf86,22,44),(0x3504a15b7f78abb87cb4,24,24),(0xc13df151a7d05c60358,24,25),(0x23fcc39f3519f436177e4,24,35),(0x9034053ae8e11479c3a,24,38),(0x48cf87ee0e94ff3ba7a0,24,50),(0xdb23973c2cc682a37544,25,47),(0x16be50cbb9e43667b30c4,25,50),(0xcf0b42bc73439b9ece48,26,34),(0x3e72020802ead71eaff94,26,36),(0x7e6b9ac2c7ca183e1ae,26,43),(0x10d5a0990e02d7cffe830,27,36),(0x5e2e8afcebb0e55df2,27,43),(0x10d3043beca554e9fba9c,27,46),(0x6603ee294b525ec40,28,39),(0x1261265495da7018e336,28,43),(0xca9661ba0ad238d2bf8,29,32),(0x6561fc4f16750a4635cc,30,34),(0x7b197835da5e568fe46,30,43),(0x1c349c97cd6a6092dac3c,31,34),(0xc5aca6921116e4900b52,31,37),(0x1812a0ca40ddbb0f174,31,39),(0x3bddd66b98d8c660cc2,31,43),(0x453df2e46c8edcb5636,32,39),(0xce05f881ca57af436546,32,49),(0x5ccf289cff1fc45f443c,32,50),(0x101fedf66d872f2ab1154,33,34),(0x20f546f2d894d96e9e32c,33,36),(0x5ed7c1947e257217afc,33,43),(0xbe235baafaa25b5a1b4,34,39),(0x1b7977bb99bcd6dcf790,34,40),(0x18197e975fcf580e6374,35,40),(0x748db4ed9e06001f9d90,36,39),(0x28ab1227b929869b04bc,36,40),(0x2d599049fc188c9bd91f,37,42),(0x193c84cd48b938d8d943a,37,51),(0xda9101020a60c30bb4c,38,50),(0xad2e663b582a44f535,39,39),(0x1d55410f1c51e96de4b1,40,51),(0x8fdf846b8b11735684,41,43),(0xba44658922158a90d94,41,47),(0x1fade325e7ba408441c93,42,44),(0x100f993e08a643c0cb2b,43,46),(0x383516ba0d87cc44aabc0,45,48),(0x139ff7a529dfbc407fbf1,46,46),(0x64fe4a0b7fe4a245c5c38,49,50)]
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
theorem conclusion : AffineWireTree.Solves t26 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C01.N26

namespace W113Vega13.C01.N27
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t27.length := ⟨by decide +kernel⟩
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3b12c8e7e0cab95f377e,0x100102111100,[.raw 2 0x37df55f 8 0x132020204012c02]⟩,⟨2,0x5b116973ce8cee09d5ce,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12c020132020204]⟩,⟨2,0xa3c1e313283730ef7194,0x100102111000,[.raw 2 0x37df57f 8 0x13202012c020204]⟩,⟨2,0x6a1de69d516ddcd058ca,0x100101211000,[.raw 2 0x37ddd7f 17 0x1320205301422021d02180415020e0f0d]⟩,⟨2,0xd58029b9fcfdb3c6493a,0x1201100111000,[.raw 2 0x1f5f57f 6 0x12d02012e02]⟩,⟨2,0x67dceccbef78d42e2644,0x11012000111,[.raw 2 0x3d77fd5 8 0x12a020132020c04]⟩,⟨2,0x1856d113fe800eea9cba,0x210011000111,[.raw 2 0x3df5fd5 6 0x12e02012d02]⟩,⟨2,0x5accce24dbe57ac9e450,0x1001010121100,[.raw 2 0x1f7775f 32 0x62b012602ac230a1a78183c0e02c50d0530052f1e240a230220061d020d140f]⟩,⟨2,0x9a00b3e5f7bfc43c5db0,0x1011010002111,[.raw 2 0x1d77fd5 10 0x130012d012a06013202]⟩,⟨2,0xea5e456185d78a00ece,0x100101211001,[.raw 2 0x37ddd7d 8 0x132020004013102]⟩,⟨2,0x30d8fb3facff814e998c,0x1010010101120,[.raw 2 0x1df775f 23 0x13201310130060a2f0a24011d011b0118011401120a0f]⟩,⟨2,0x5807ecaae9e8aabd3bf6,0x1101001010021,[.raw 2 0x177ddfd 17 0x12f020c04012b192a012732243222190b]⟩,⟨2,0x445e33d3875daeac84a0,0x111001020011,[.raw 2 0x357dff5 40 0x52f012b32230220161d02160a0e020d3c110530192e012b6e243223021920180211020f280c5515]⟩,⟨2,0x6150c78f8a56994379c4,0x110101020011,[.raw 2 0x35ddff5 32 0x530052f1e240a230220061d020d140f062b012602ac230a1a78183c0e02c50d]⟩,⟨2,0x1c101893ae0a0f6ea60,0x10011002111,[.raw 2 0x3df5fd5 10 0x1320130012a06012d02]⟩,⟨2,0x185b79968d4e5daeefcc,0x101101010021,[.raw 2 0x375ddfd 23 0xa2f0a24011d011b0118011401120a0f01320131013006]⟩,⟨2,0x3d587746945ef06818e8,0x1010110121100,[.raw 2 0x1dd775f 27 0x19313230022b01290128642414200a1d1e181415140f7d17012f02]⟩,⟨2,0x2674a172f8285f2abd70,0x101001020011,[.raw 2 0x377dff5 27 0x12f0219313230022b01290128642414200a1d1e181415140f7d17]⟩]
def pts : List (ProductTerm t27.length) := [(0x15bf34144f62282a9904,0,43),(0x68b6cbd40705b253f4f2,11,43),(0x6956059c4e0f3cc669462,12,47),(0xb04596aa9c08db5aa41c,13,47),(0x502af95a943d8a868a3c,14,14),(0x843af06c19daec44d764,14,24),(0x43d1b0d160200c3b7d960,14,36),(0x170a7f424edb3994f3f8,14,43),(0x6a36bc8db1f3f5360ac,14,46),(0xdce5f334d1c8ca9666e4,14,48),(0x2ce3159b0567688dd22e4,15,36),(0x37d08b2f0c96eb6b4bc,15,43),(0x12f7a108500ffe3262afe,15,47),(0xc917fee4a04cdc07222a,15,48),(0x22b7768d2757e440fb442,16,48),(0x584a63224afa9165fc8,17,17),(0x41ec225ae498d716832,17,47),(0xa4e5b2874a7b8b7b490c,18,25),(0x12b4bb0987307cbb9738,18,43),(0xbde7d450defa329a6f10,18,44),(0x271a60c78008267ee561e,18,45),(0x874fe152d3bcb362b2be,18,49),(0x1d21cafbd9d548fd69fbe,19,47),(0x46e8947f25cc9c1504ce0,20,34),(0xbb6ab78e77de9b83f046,20,47),(0x15e8819c47a2fdd554b8,21,24),(0x17dcdc7b413c4ed6cd64c,22,34),(0x33ef62b9f5bcba5fdd98,22,36),(0x2fa2c8dd3985a84388acc,23,34),(0x185db4e97f29066eed946,23,44),(0x110ce19d6f9ea842f2428,24,24),(0xa0597c5f23d7aa854c1c,24,25),(0x998368f4213e6d082a4,24,35),(0x45eeedc4e84e2ad0374,24,38),(0xd33b79263cbd5172054,24,40),(0x1bb822c8147212b8a6378,25,48),(0x32c02ac5bb057ad1e6ec,26,48),(0x45135c1f6afe61f983b6,27,37),(0x23370df71ff97694592,27,39),(0x44491d3e121eabc54a7f6,27,46),(0x26090670f508d9f73be28,28,34),(0x7aed960673fab124d1648,28,36),(0x1e83d3b7af52e480f20a,28,43),(0x1caf61176857cf47d5dc,29,29),(0x10d10d4f5facb01cf0296,29,42),(0x496fed5e1e83504019a,29,43),(0x39913ee5a2bd25fa28f22,29,44),(0xd93080ea1938dd7b3c26,29,47),(0x561fbd515f68bbb99922,29,49),(0x544ae031e0ea50119546,29,50),(0x75c662d5ff8290a21ae,31,43),(0x177ff9d4e753589fb070,31,45),(0x33209bc2551987777f48,32,32),(0x2cc134fa57460f26f1c9e,32,50),(0x3395b0aef49bb465ff1a4,33,34),(0x4e85bcb8127d834465b58,33,36),(0x52a9ac50831c9cea732,33,43),(0x236caa53d35ab48a344e,34,40),(0x2d8f8b190c241dcdfed4,34,41),(0x100f81d1a78d2423df90,36,38),(0x61371b6c45e0587fb888,36,39),(0xc49626a346fea83dc12,39,45),(0x1420268a66d06d96f201,39,50),(0xd58eaf1bf54fee178a,40,40),(0x11184ee32cfe238dfe1,40,44),(0x3eb7c14ae4b9ddd90845,40,46),(0x5e612ee4dda206db944,40,48),(0x1ffb60245303fd681b7ea,42,49),(0x19c05182f3ff2d27c7,43,43),(0x5bc1b60078499f9fa9c7,43,46),(0x1d014eb890176e719798,43,48),(0x18c2f1a281dda2c94815d,45,47),(0x1ca2b055409a36031a3fa,46,48),(0x7c1e9a389e2f0415079a,47,48)]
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
theorem conclusion : AffineWireTree.Solves t27 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C01.N27

namespace W113Vega13.C01.N29
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t29.length := ⟨by decide +kernel⟩
def p : Fin 16 → CachedRows.Data := ![⟨2,0x33898c0e6f2c546531fe,0x1102100111000,[.raw 2 0x17df57f 6 0x12d02012a02]⟩,⟨2,0xd06149dafaf7788c8e78,0x102101111000,[.raw 2 0x37dd57f 23 0x3c2300c2b07273c1f0a1c0a1a32163c1203db11013102]⟩,⟨2,0x3f949dac2188ccd2efe4,0x1201100111000,[.raw 2 0x1f5f57f 6 0x12d02012e02]⟩,⟨2,0x30f7c7497ffe5e2c543c,0x101101210001,[.raw 2 0x375ddfd 17 0x1300200041931012b012732243223190b]⟩,⟨2,0x9596673f4518958d2424,0x100101111020,[.raw 2 0x37dd57f 27 0x643001c82f0d2b082704d82401c823321e2816321302c513013102]⟩,⟨2,0x3319db9ea32595416b74,0x101201110001,[.raw 2 0x377d5fd 15 0x1300200041931012b012732241909]⟩,⟨2,0x52db65a39397c0110774,0x1012010001111,[.raw 2 0x1df7f55 23 0x29331082b0327281f28160a1428120a0e02ac11013002]⟩,⟨2,0x4317aca3bc18e338341c,0x1012010000111,[.raw 2 0x1df7fd5 23 0x1310203c2300c2b07273c1f0a1c0a1a32163c1203db11]⟩,⟨2,0xc8fb130719c624f884cc,0x1010010201110,[.raw 2 0x1df7f57 17 0x1931012b012732243223190b0130020004]⟩,⟨2,0x10a72a8d2ebadfe5db7fe,0x210011000111,[.raw 2 0x3df5fd5 6 0x12e02012d02]⟩,⟨2,0xa889c841fee5b6217ba4,0x1101001010021,[.raw 2 0x177ddfd 17 0x12f020c04012b192a012732243222190b]⟩,⟨2,0x1d5af547a1cff74b19aa,0x1001010121100,[.raw 2 0x1f7775f 40 0x62b012602ac230a1a78183c0e02c50d01962e062b012904d82402ac230a2101b41d02ac0c03db11]⟩,⟨2,0x121c29b4d5321a9bb2a6,0x101101010021,[.raw 2 0x375ddfd 28 0xa2f0a24011d011b0118011401120a0f1931012b012732243223190b]⟩,⟨2,0xa7db1f3f416bce5461ce,0x101001020011,[.raw 2 0x377dff5 34 0x12f0203f4312a2b0b290b280c8e24142101c82001dc1802ca156e1402ca0f0cc017]⟩,⟨2,0xd8b55916913ce0d6b58,0x100101011120,[.raw 2 0x37ddd5f 17 0x192f012b012732243202190b012c022204]⟩,⟨2,0x2030d115d868e7691da,0x100100111120,[.raw 2 0x37df55f 17 0x192f012b0127322432223202190d012c02]⟩]
def pts : List (ProductTerm t29.length) := [(0x11404ac616bf4f6b34574,0,40),(0x19eb9aa12cb05790832ec,12,17),(0x363aae92ffda8ece9f238,13,36),(0x40647b2f3fad56d1bb4e,13,46),(0x137e10cd1eecd2fd9acf4,13,47),(0x4c8a59b83376ffff0338,14,14),(0x56c6b59b209545054fce,14,43),(0xeb1654bd21aaf837c28c,14,46),(0xe2fde28a88bbf80f002e,14,47),(0x147282eb6a5fb539d0f4,15,17),(0x416fd2f6f4039e5d0a50,15,24),(0x936509a042b582f7220,15,43),(0x2942db41a33d8fb536d0e,15,46),(0xb179566117bcd660864,16,16),(0x15fefbb93390ae42a004,16,17),(0x609eaaa87254b75cc710,16,31),(0x31e5386d221d2e4eb284,16,32),(0x9840ae7a7b5ea277d05c,16,36),(0x5971e318703b8830b830,17,25),(0x2f9ee79a0ad3214f441e4,17,45),(0xedd648d44da42f1ad468,18,36),(0x154ad5281c3176998c7c0,19,36),(0x2291163aeb7e2b60bd9a8,19,47),(0xfddf125d92fdc237c94,20,32),(0x44bbd71f83f991abf9a7c,20,35),(0x2fa39234f8e65a30c86,21,43),(0x306848e3fc45f4c298b34,21,48),(0x8c73fc06fc452f7722f92,21,49),(0x44e1f3bfda9155e1cb1ec,22,34),(0x27fb095d3cd77c96838,22,39),(0x30e87d6847d11608a6b4,22,43),(0xfe0bdcc70abdbe0c9a7e,22,44),(0x36b032ee641cd01dd3c4,23,34),(0x1b3e996bd23c0773e43f8,23,35),(0x5945a86819bc8265204,23,40),(0x39c3da9e6ebc2ecbd6a38,23,48),(0x12504b1ee5774f12dd60,24,24),(0xb93829f4a3d2c2d1b87c,25,47),(0x14bfd0dbb141c49b5cb7e,25,49),(0x8a9bea4a5a6d52f783de8,26,36),(0x18b8d1cbdbbe5b2077d6,26,43),(0x22aac7441161123a5e032,27,46),(0x103e089ab243c2314ba2,28,39),(0xacba28e6337dae94fe,28,40),(0x243983cdf82976b74a66,28,43),(0x97a5fd5cc657178c1c1c,28,48),(0x28659f705e289f8355f4,29,32),(0x14cf2b4f47b61d012538,30,32),(0x55c2472bc146a16b09c,30,43),(0x4de90227bc08287fc68,31,40),(0x12964eedcfac4d68c5636,31,48),(0x315da58ef5eeebba82d4,32,34),(0xa645258e3fb4396bcac,32,39),(0x1524aa8dc37dc5e28cb58,32,48),(0x5307921087ae14ab07ec,33,34),(0x5eb31f376f428fca1bfd4,33,36),(0x19dd5b8a7f1a8189c464,33,43),(0x80664419bfe67982c9d6,33,48),(0xc325f7c57af0ed13696,34,39),(0x34903569a1b58ca4d7dc,35,40),(0x2ea17db1f2db84bf7848,36,38),(0x10d2439efcc336908b7c6,36,39),(0xedaf6d9e05f151a4a0c8,36,40),(0x51e734a12a52804c229,38,43),(0x24ce7d4fb02182338c18,38,48),(0x6c0903570602b403505c,38,49),(0x10d5112122b1896d2e1,39,39),(0xd086811d3acba85ff6f,39,42),(0x1d575d9b2782c7394e49,39,44),(0x3c601fd54d67db000524,39,49),(0x5624bd08a437964152,40,40),(0x1383eb776dfc7678922e,40,42),(0x1490fa601fe4b21f6fc,40,43),(0x196ebcd1a17c0671f5a,41,43),(0x2834030a07d885f58852b,42,44),(0x13b6f89e83f3e07149dab,46,46)]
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
theorem conclusion : AffineWireTree.Solves t29 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C01.N29

namespace W113Vega13.C01.N30
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t30.length := ⟨by decide +kernel⟩
def p : Fin 15 → CachedRows.Data := ![⟨2,0x91280b8c1e6d2fe784,0x100102111100,[.raw 2 0x37df55f 8 0x131020204012c02]⟩,⟨2,0x1869b9fc134c3426b4e,0x100102111000,[.raw 2 0x37df57f 8 0x13102012a020c04]⟩,⟨2,0x10aa178480269666920,0x1201100111000,[.raw 2 0x1f5f57f 6 0x12d02012e02]⟩,⟨2,0xc71f839fa4043f028e,0x100101211000,[.raw 2 0x37ddd7f 10 0x13102012a0222020c06]⟩,⟨2,0xa8ca764066149f0b42,0x11012000111,[.raw 2 0x3d77fd5 8 0x12a020131020c04]⟩,⟨2,0x5ed89cc0df92fc722a,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12a020c04013102]⟩,⟨2,0x28e41c4fe0b40da1a2,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12a0222020c06013102]⟩,⟨2,0x881c8826be69d0fc8e,0x1001010121100,[.raw 2 0x1f7775f 40 0x62b012602ac230a1a78183c0e02c50d01962e062b012904d82402ac230a2101b41d02ac0c03db11]⟩,⟨2,0x57a50e9e8132498416,0x110101020011,[.raw 2 0x35ddff5 40 0x1962e062b012904d82402ac230a2101b41d02ac0c03db11062b012602ac230a1a78183c0e02c50d]⟩,⟨2,0x14250fb430d2b5a4d20,0x101001010021,[.raw 2 0x377ddfd 25 0x12f02052b01fa24042102190217341536143610020f028913]⟩,⟨2,0x20efe1e627e785a042,0x101001020011,[.raw 2 0x377dff5 25 0x12f02052c012b32240220021d0a1802160a150c0f1e0a3215]⟩,⟨2,0xa604b82f5b7c5fbb3e,0x1010010201111,[.raw 2 0x1df7f55 31 0x5f2e042b02e82401aa236e160415021302120210020f01aa0c029317013002]⟩,⟨2,0x12fb9be0d2696b178e,0x1010110121100,[.raw 2 0x1dd775f 25 0x52c012b32240220021d0a1802160a150c0f1e0a3215012f02]⟩,⟨2,0x701a42f918fc7ba6c,0x100101011120,[.raw 2 0x37ddd5f 17 0x192f012b012732243202190b012c022204]⟩,⟨2,0x2909f197f058df1178,0x111001020011,[.raw 2 0x357dff5 52 0x52f012b32230220161d02160a0e020d3c1101aa2e072b05b22402c023041a021901ca180217041504110210060f02c00c048d1b]⟩]
def pts : List (ProductTerm t30.length) := [(0x7f8b88eff400d957b0,0,16),(0x29b4c8b16d2b373e594,0,24),(0x713ea36e1cbb1cfb8,0,25),(0x151b5134d083a566f76,0,41),(0x604bd4b30abaafaf2a,11,43),(0x2554cd35414c6fa4b7c,12,18),(0x164a0629ef0ee5acca74,12,47),(0x32465cca5abe47b5dec,14,14),(0x108c5500f01e4c00968,14,24),(0x10c90eaf8fdf1d3d1070,14,36),(0x20e5b6670a848f0d86,14,43),(0x152c35c655d3a2e2280,14,45),(0x2b48572670bc2a2390,15,43),(0x4214b69f1fb3fda3ea8,16,36),(0x173affcbf6fa598e86,16,43),(0x82f8567f8c1e5ffed2,16,45),(0x1f4d25ea53e6561600,17,17),(0x1839b689b4a2ecab358,17,36),(0x1d703cea202cd9c53de,17,48),(0x45211bdfdcff6518954,18,34),(0xea55330699b5552ddc,18,36),(0x5bce7a57146a4daf6,18,39),(0x4562086047880c5dfe,18,43),(0x1213e1d429395b5c442,18,45),(0x19099961c22e59d6102,18,49),(0x34611142d9ae2d8932,19,47),(0x3b45b4ad7beccfa1c0,20,32),(0x54dfe3a4575efa50038,20,34),(0x43a288c4440a6d488c,21,29),(0x478e194e61810d8c85c,22,34),(0x2bf162f4b16290b63dc,23,34),(0x1e23804914cdef4ed7c,24,24),(0x2f5f0c29130afe36bc,24,25),(0x26688dedc3e585c1a,24,40),(0x8c8dec8bcd1d7433b2,24,42),(0x481d2ab72d5316e5c9e,24,44),(0x19615eb1bf99e1a1cc8,24,47),(0xdbbc362cbd856c8d9a,25,45),(0x1ecf737809f755e65fc,26,36),(0x4be30eaf24e8b6b06,26,43),(0x2fa68d1c8cb6afe3fcc,27,34),(0x1beb181f2ed3f2106c,27,37),(0x13fe5f78e5ca85d6e,27,39),(0x26f78bb91a912dcf24,27,43),(0x75b44f6a37f3163ff28,27,46),(0xd7b89a2eafb2c76468,27,48),(0x94d47b6713fba182184,28,36),(0x24b78dec7faea21db4,28,43),(0x169fd73f42c18cd6940,29,34),(0x53443a79d06e38ae3fe,29,44),(0x1d0802bbf2722f4a714,29,47),(0x9cb1d63e4c1b6e57b0,29,48),(0x18cca1945c331011264,30,36),(0x18798b8032bbca67934,31,36),(0x67b40e976ea8abdd2,31,39),(0x169933813a5d4f65e,31,40),(0x1744eb3afe47452da3e,31,45),(0x3ebe2c215fb951ea6,32,39),(0x117da8291b041bad8e,32,43),(0x3bda8b5f5234193163c,33,34),(0x5a6c8fbfa7a3f2d96a8,33,36),(0x82925b05046ab4068,33,43),(0x57882a0aa02a120aa,34,40),(0x4e619cbab369e274de,34,43),(0x7c6e4edad68cd6f638,36,39),(0x3857775f036e7ab0c,36,40),(0x2f24e613a9124ab6b9,39,45),(0xaddeaa4ed86f446a6,39,49),(0xd4318ced9b8bccdb,40,40),(0x1dbc6b28269a519b07b,42,48),(0xcbb9178aa6855a3f13,43,46),(0x98d2e1b66d641dcc13,43,47),(0x44cc56a4ed734eda1c7,44,44),(0x40c19f22031809e4556,44,47),(0x22b25cb88a4d3ecfba2,45,47),(0xb98d604eab09a826e0,47,48),(0x6da5fdb573101f7f184,48,48)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t30 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C01.N30

namespace W113Vega13.C01.N35
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t35.length := ⟨by decide +kernel⟩
def p : Fin 11 → CachedRows.Data := ![⟨2,0x20fa056b7cd8d06b01a,0x1100100111200,[.raw 2 0x17df57f 6 0x13102012a02]⟩,⟨2,0x17cab0f0032c82ebf48,0x1201100111000,[.raw 2 0x1f5f57f 6 0x12d02012e02]⟩,⟨2,0x94c515c095b708bcae,0x1102100111000,[.raw 2 0x17df57f 6 0x12d02012a02]⟩,⟨2,0x70e4ab93f3f244efdc,0x210011000111,[.raw 2 0x3df5fd5 6 0x12e02012d02]⟩,⟨2,0x5a3633c1848517b580,0x12011000111,[.raw 2 0x3df5fd5 6 0x12a02012d02]⟩,⟨2,0x4ee505f10101b0aeaa,0x1000100121100,[.raw 2 0x1fdf75f 27 0x13302332b1a2909e2230a200a1e0a1c04881b141a02980d0aad13]⟩,⟨2,0x39b2fe470ac785835c,0x1001010121100,[.raw 2 0x1f7775f 36 0x62b012602ac230a1a78183c0e02c50d19331932322e012b012964243223281d0a126413]⟩,⟨2,0xcb500864e70953fba0,0x110011000211,[.raw 2 0x35f5ff5 10 0x12e020133012d012a06]⟩,⟨2,0xf08bcb4173255b56e,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13302012e012d012c06]⟩,⟨2,0x142d43aa7435af016e8,0x1020110101100,[.raw 2 0x1fd775f 29 0x12f02042b01c3230220011e511d011c021a01160113290e020d01cd17]⟩,⟨2,0x6410e1eac18f528db0,0x111011020011,[.raw 2 0x3575ff5 27 0x332b1a2909e2230a200a1e0a1c04881b141a02980d0aad13013302]⟩]
def pts : List (ProductTerm t35.length) := [(0x51fdf1b9906ca20592,13,43),(0x3e9a0a61bc7be74ae70,14,35),(0x4ba4891c1fcf34f57a4,14,50),(0x37a532cd03768dbbba,16,43),(0x1fc478ee800867e8a7c,17,45),(0x12fd315ddc4f94f73c8,18,19),(0x1b63e46bdc4384873e8,18,21),(0x8b18049f025304b950,18,32),(0x12f3c837026e169240,18,41),(0x3715b17e9de6801e88,18,43),(0xf1a360253935bd9514,18,44),(0x20213340054d0f19e4,18,50),(0x40c10e358feb882f8c,19,43),(0x303e4416ea1fa9182,19,51),(0xba01d3eb017567b1e0,20,25),(0x4386ec9b9b2f4afc,20,30),(0x52e3e7466ed7f176d58,20,34),(0x8067a97574cc0bc58d4,20,35),(0xa007b4e25d9d37dcc0,20,51),(0x101f95ea6f764e59590,21,25),(0x26f009e64a0188621a8,21,36),(0x29bd28fb7e8d775aa9e,21,44),(0x2749ede7fd66ee93514,21,50),(0x3fa52e94bf084328da4,21,51),(0x17b20810ecc3f9b298,22,25),(0x4814c0e61cec3016ac,22,30),(0x1f4b4d57157f6bbabd0,22,36),(0x6c4982f5014a49f8620,23,34),(0x24213fda7ee383dc4c,23,35),(0x1b233e9d582025a6420,23,51),(0xd6017125aa9f2a1a058,24,34),(0x14b6c3f97802c87460,24,39),(0x1d4e9646198c1bdd50,24,43),(0x1d2765d749c5e89168,25,29),(0x129638811a391c7d1f0,25,44),(0xdeb9cde4c15f70ea6,25,51),(0x14cd4bbf1a7748d7084,26,36),(0x12eab1b76df17aea598,26,50),(0xcf8faf26cf953e8254,27,27),(0x19f377c65a6ebcf5534,27,29),(0x1d2765d749c5e89168,28,29),(0x29337cddfb83ea66474,28,36),(0x5ea608c0401d89e60,28,39),(0xc3e1d71670b4662ebc,28,44),(0x7365fc8e158f0b06b8,29,29),(0x139a530597bcf1c4954,29,30),(0x1ef75172fd6c0bda12,29,39),(0x146bff5b0bbb52550c,29,43),(0xf7f627f5019125d69c,30,31),(0x67ef9edecd96e844f44,30,36),(0xdec967b14aac841ae4,30,44),(0xd537da370510db6918,31,31),(0x3064da0687ed6892920,31,35),(0x12d7b5bb2b243a0ae8,31,40),(0x28bd8424573fa9b2d8,31,43),(0x122ccffec5db32ab6cc,32,44),(0x2c64d543f315cdff1e2,32,51),(0xa1aeff86055c2080ae0,33,34),(0x299220125a34bd98e38,33,35),(0x386cc5b495ff705c114,33,36),(0x17dc5a10fcffeced1a,33,43),(0x296ce6c48a6b37f12c,34,38),(0xd5eb3d0bb1da74165c,34,41),(0x6122051d9b102d8cc2,35,39),(0x71216d852086149a84,35,40),(0x22927f9a245ec23b0,38,43),(0x11693c21771f64bef5,38,51),(0x18ca024f3b2961469,39,39),(0x77fada91e3f8f9bb48,39,42),(0x2cf4af781b00110da0,39,44),(0x3433418b418653a416,39,45),(0xbef2ea02fc3f68f198,39,51),(0x2b907a14f587e4a4cc,40,42),(0x3520fb849cd60ec14,40,43),(0x43d17c8c7eb41bab92,40,44),(0x14cc0ed8e8cb218f46,40,50),(0x7c1eeec3d5d6b37c8,41,51),(0x27ce4f9bf22ce7de61,43,50),(0x9d282a79f25a0950e0,43,51),(0x3f92275af7c580220b,51,51)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t35 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C01.N35

namespace W113Vega13.C01.N38
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t38
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t38.length := ⟨by decide +kernel⟩
def p : Fin 11 → CachedRows.Data := ![⟨2,0xe8b8a84ec2b4c07292c,0x1100100111200,[.raw 2 0x17df57f 6 0x13102012a02]⟩,⟨2,0x6d91dcd88de376fb256,0x12011000111,[.raw 2 0x3df5fd5 6 0x12a02012d02]⟩,⟨2,0x15aef4b679b83aedcde,0x1201100111000,[.raw 2 0x1f5f57f 6 0x12d02012e02]⟩,⟨2,0x1de9d2cbb5159ef4dd0,0x1102100111000,[.raw 2 0x17df57f 6 0x12d02012a02]⟩,⟨2,0x19a8386bae4d9ebd520e,0x210010000111,[.raw 2 0x3df7fd5 19 0x13502032b022701261925141314120a117d0f]⟩,⟨2,0x8d2b11d4ef919ba9b44,0x1001010121100,[.raw 2 0x1f7775f 40 0x62b012602ac230a1a78183c0e02c50d01963501962c062b012902ac240a213c203c1d3c1302c513]⟩,⟨2,0xe726936980544009cac,0x2100100111100,[.raw 2 0x37df55f 6 0x13102012c02]⟩,⟨2,0xac801c66bfcd95c7506,0x1201101111000,[.raw 2 0x1f5d57f 19 0x32b022701261925141314120a117d0f013502]⟩,⟨2,0x865f3071eecdb5ca68,0x110121000011,[.raw 2 0x35ddff5 21 0x133022404062b012602ac230a1a78183c0e02c50d]⟩,⟨2,0x6ce8f1946ce5553736,0x110101020011,[.raw 2 0x35ddff5 40 0x1963501962c062b012902ac240a213c203c1d3c1302c513062b012602ac230a1a78183c0e02c50d]⟩,⟨2,0x8074da8f7f4ef564ae6,0x1020110101100,[.raw 2 0x1fd775f 29 0x12f020534042b01be230220501d021c021a02150213280e020d01cd17]⟩]
def pts : List (ProductTerm t38.length) := [(0x6b31cfd7b9a73262962,0,40),(0xae128acbaf15a0523a6,2,39),(0x37eecc51c3bd092b90c,14,43),(0x1f4e41b26dc78358ed90,14,50),(0x1a86b3a8c9135cae1ec,15,49),(0x5313fdc6083d1bd2344,16,22),(0x21eae21aa4129e61ebe,16,43),(0xff1a04a238e2d380750,16,49),(0x9b9b05fc587e93a01d8,16,50),(0x3fa26017a38ac002c7c,17,24),(0x5554ab173ad8c22b1a,17,38),(0x1afd7e8efbbda6c889a,17,39),(0x547a2c09f7b19358822,17,45),(0x214201d9e29282fb6f4,18,18),(0xb2cf929b5c133083194,18,19),(0x6a0de3b6195161c00e8,18,21),(0x27e680bc8ae53149588,18,32),(0x1324100b2cd6914efe8,18,39),(0x1b07bb6bab83eb658ba,18,43),(0x24d3a7b5651ef2a5b38,18,50),(0x902bda9dec9b59f6b9c,19,19),(0x616395d5e2290daa8f4,19,20),(0x503aa7d24a98eebc8a0,19,28),(0x800b87e3677ef94a264,19,29),(0x3ff132cba2026b3a2fc,19,32),(0x1a0b906aa3dfc06e4b0,19,39),(0xf9572c62432ef41ff04,20,32),(0x24be951374a0f55f9b50,20,34),(0xb287d5f4be5330c55c,20,35),(0x11bb6683aa66f26e4dd4,21,21),(0x168840f66847bc70d4,21,32),(0x122edad92902c846576,21,43),(0xb3198059f67d6303f9c,21,47),(0x3c533bb90c31058fc340,22,36),(0x10151598c8be7d23e6,22,39),(0x799c335da5a751b64,22,40),(0x5b2fcebb2b8ce92164,22,41),(0x977cf84515d6b8cc1e,22,43),(0x217256031afec3dd374e,22,44),(0x5051030a139099e3f7ec,23,34),(0x2ec37fdacd51ef75322a,23,42),(0x17bbdf5b18a58eb96f4,24,24),(0x12399546d459f6c987bc,24,34),(0x1067acc8448166ca491e,24,53),(0x341bfe4ea77a2633aede,25,48),(0x5abeb314d151f5be2414,26,34),(0x4403ea5f921791a4604c,26,36),(0x2afd91846e59f3c3920,26,43),(0x96d6fa300434fece34,27,27),(0x674b5dbb7174c2554014,27,53),(0xd0950269b08f933e184,28,29),(0x3273385c6cb69f0e40b4,28,36),(0x9a47b06aef18e43bd0,28,43),(0x3fa26017a38ac002c7c,29,32),(0x1468bb24096a5e7d72,29,39),(0x3fa02c49cdbbc7af478,29,42),(0x76e1aad272bf5b6f29f4,30,36),(0x20177c770253cb096fe,30,42),(0x1695066e955bcab8e80,30,43),(0x30e85806b869d3ce2148,31,34),(0x8350e968e957202cc40,31,53),(0x1cf3f4cd1bb920de824,32,36),(0x2d56447a54bb38fb6,32,43),(0x254f79b49cb93c7ca8,33,36),(0x19a72d6cd9c3cf48b1c,33,43),(0x42d74640b090b7c3606,34,38),(0x9836eb052af7133d064,34,39),(0x368e911e157fe6429c4,34,41),(0x238fc4cede8bf4e3d78,35,40),(0x9c87487c24e590bca3d0,35,48),(0x42b894ed298d853ac00,36,41),(0xca5359707423b66c9cc,39,42),(0x2e48d2515866a630d,39,43),(0x285b76acf50dee888c7,39,48),(0x101abb52f045f81088,39,53),(0xb66b2e4351fdc8db1,40,43),(0x19effce7174fc52a1ba,40,50),(0x293de3e33ef9456e24d,41,42),(0x48d4b92586d340a7ab,41,43),(0x209cf6808790bd363e09,52,53)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t38 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C01.N38

namespace W113Vega13.C01.N39
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t39.length := ⟨by decide +kernel⟩
def p : Fin 14 → CachedRows.Data := ![⟨2,0x4bed4c051fcff44dee6e,0x1100100111200,[.raw 2 0x17df57f 6 0x13102012a02]⟩,⟨2,0x20e2669c283814dcc768,0x1102100111000,[.raw 2 0x17df57f 6 0x12d02012a02]⟩,⟨2,0x1f3625aff814d4995f8c,0x12011000111,[.raw 2 0x3df5fd5 6 0x12a02012d02]⟩,⟨2,0xd7c01e979b40f0ed330,0x210011000111,[.raw 2 0x3df5fd5 6 0x12e02012d02]⟩,⟨2,0x6196bbcff9889686eb0,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013502]⟩,⟨2,0x5d36f3fab28545d01ba,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502012e02]⟩,⟨2,0x1ba3aba72d1f5d3b6f76,0x1201100111000,[.raw 2 0x1f5f57f 6 0x12d02012e02]⟩,⟨2,0x2b87b32169314338c2b8,0x110010002110,[.raw 2 0x35f7fd7 8 0x134020135020004]⟩,⟨2,0x53fcd20f529a2a9508,0x110010002111,[.raw 2 0x35f7fd5 8 0x134020004013502]⟩,⟨2,0x2348bc88968492142180,0x1001010121100,[.raw 2 0x1f7775f 43 0x62b012602ac230a1a78183c0e02c50d01963101962e01962c062b012904d82402ac230a2101b41d03db13]⟩,⟨2,0x86631d5813b59b7cf56,0x2100100111100,[.raw 2 0x37df55f 6 0x13102012c02]⟩,⟨2,0x166e18db920f31d2c26a,0x1020110101100,[.raw 2 0x1fd775f 29 0x12f020534042b01be230220501d021c021a02150213280e020d01cd17]⟩,⟨2,0x7038dde142168edc344,0x1001101112001,[.raw 2 0x1f5d5fd 8 0x135020004013402]⟩,⟨2,0x464295b2c19293f579a,0x11011020011,[.raw 2 0x3d75ff5 11 0x12b192a01291907013102]⟩]
def pts : List (ProductTerm t39.length) := [(0x2538e3f354c858ca2650,0,40),(0xa1a3e4bfd028751ac40,13,19),(0x2ec04e58dee91534a8a,13,43),(0x5e4254ccc68920fcb2dc,14,35),(0x59ec8c4817999851afe,14,49),(0x97ab69baf81cc1f9027a,14,50),(0xf78412a3fc6c2c510be,16,43),(0x2d9c9cf298da0d205c4a,16,49),(0x14ea98c45f2658b7243a,16,50),(0x4f32d6bfad9754fc650,17,25),(0x1f128cfd449929da01c,17,39),(0x91811ad1b53245b9a9c,18,18),(0xcad54db87efa21d8f2c,18,21),(0x89e4d4afae1dd8056e4,18,29),(0x19e35b7c5669a9ec0c3c,18,32),(0xac7a08da346f6123046,18,43),(0x7bd789e56e3f7f07ab8,19,19),(0x2d0da6a46bd589836e4,19,28),(0x5fe0783fc27cfddfacc,19,29),(0x4ec9e3410269f5843d4,19,32),(0x26e717abc10fe77abc8,19,39),(0x429182587cf3fa618e,19,41),(0x788a50de8273fb4aa64,20,30),(0x56085ff1bcf1417c9648,20,34),(0xe93f8d9598dd0c0b7308,20,35),(0x2ac6df4657030d253658,21,21),(0x23800b35393fbd1e284,21,43),(0x7a271b5ff78d980e0c9c,21,47),(0x792903f12cd1b468abd8,21,50),(0x18fd3ea0c157550e3216,21,53),(0x24e4503babca535e8dd8,22,25),(0xbb557120baca3e6ab920,22,36),(0x17c8b2573c8d7f5a75c0,22,50),(0x2c4566aba670ca42c060,23,34),(0x1bcc3e8e90772f02f33c,24,24),(0x131c8bd3fdc952089b04,24,30),(0x1153dc682eedc177cd40c,24,34),(0x287e1a95f0e8b32137a,25,43),(0x4ed26e3ef8e43a448316,25,48),(0x56146921536797a18bfe,25,53),(0x3385731e20048234fb20,26,34),(0x289a8288bbbec66da95c,26,36),(0x296714be50d7659fc1ee,26,49),(0xb252a4c5423cd2bd2bd8,27,52),(0x53b70b7a618f7467dfe0,28,36),(0x1d09ba6049862d56da40,29,29),(0x200a3ca24922617e586c,29,30),(0x3a02346138dca4611bc,29,31),(0xee27a5f5b43dc2119de,29,51),(0x1be15fdb7dca3c214df70,30,36),(0x42cafb08949ca70fd428,30,42),(0x186db988ac8261bfd0f8,30,48),(0xbeb19d1258d1a78b7fe4,31,34),(0xdbb8022530bc7ce7584,32,33),(0x12383f73e41ad52252dc,32,36),(0x1bf0b36e11130434368,32,43),(0x19a185af098ed6654560,32,48),(0x3316b98f1308493169d2,32,50),(0x54846248dd40f03fbb5e,32,53),(0xd970a78d0d91886e93c0,33,34),(0x1215a60ad72d71d55568,33,35),(0x3b0ecf768bdbdda4b4f4,33,36),(0x2db325f7bd5e2b7347a,33,52),(0xab7d61cd33be7ece9fa,34,38),(0xab525404deb59a0dba8,34,39),(0x2074a272777890ddab06,34,41),(0x10f560c4fab970b4cc6a,35,48),(0x18c24690c02acf3415e,36,38),(0x3ff002f4b0fcef54b5e,39,52),(0x8662bee75c563a4fc91,40,42),(0x1706ba8f453defdc70,40,43),(0x39575053460472a4a01,40,50),(0xfb82cdc6251a6f8c7b9,40,53),(0xced6f3ba9e09d529af,41,43),(0x94f7101c369294a2b9,43,43),(0xeced3458e39e3382b82,43,46),(0x131913416d959043eedc,43,49),(0x1528eda76d6fc1d9ca21,43,50)]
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
theorem conclusion : AffineWireTree.Solves t39 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C01.N39

namespace W113Vega13.C01.N40
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t40.length := ⟨by decide +kernel⟩
def p : Fin 17 → CachedRows.Data := ![⟨2,0x10547be113f00affb8f252,0x1100100111200,[.raw 2 0x17df57f 6 0x13102012a02]⟩,⟨2,0x7f5fd7e473bcb504af598,0x1102100111000,[.raw 2 0x17df57f 6 0x12d02012a02]⟩,⟨2,0x23552bcc4b20cefd424fc,0x1001102111000,[.raw 2 0x1f5f57f 11 0x1934012b01271907012e02]⟩,⟨2,0x1982f79c05fd156dfde75a,0x210011000111,[.raw 2 0x3df5fd5 6 0x12e02012d02]⟩,⟨2,0x93d7f792578cd1900d386,0x110012000111,[.raw 2 0x35f7fd5 11 0x12e021934012b01271907]⟩,⟨2,0x29969e2eb04a33b60bc1d0,0x2010010001110,[.raw 2 0x3df7f57 10 0x1320201340133013106]⟩,⟨2,0x7a8452b2907f2c3305b54,0x2110010001110,[.raw 2 0x35f7f57 10 0x1330132013106013402]⟩,⟨2,0x1e72074fda69bacdbe4c,0x1000120111100,[.raw 2 0x1fdf55f 27 0x5031502f4b2e032b0196240221021f22194018020f01f015013302]⟩,⟨2,0x1019a4485e0bad4db05584,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13102013302]⟩,⟨2,0x2d2c4cf2e630aebb05748,0x1001010121100,[.raw 2 0x1f7775f 50 0x62b012602ac230a1a78183c0e02c50d01963402ac3201963103c22e0c2b0129062809b02404d8230a2103a41d3c1308b319]⟩,⟨2,0x11838d74c139d05acaeae2,0x1001020111100,[.raw 2 0x1f7f55f 21 0x62b012602ac230a1a78183c0e02c50d0133022404]⟩,⟨2,0x3fe87a0ae7def7fe4b5cc,0x1100100121100,[.raw 2 0x17df75f 11 0x13102012b192a01291907]⟩,⟨2,0x21d2f6e3b43ce33fae9a6,0x1020110101100,[.raw 2 0x1fd775f 27 0x12f020533042b01be230420501d021a02160213280e020d01cd15]⟩,⟨2,0x2d9380ae0546cb50e5694,0x121101110001,[.raw 2 0x375d5fd 23 0x32341933012b0128642214200a1d0a1b0a0e4b13013202]⟩,⟨2,0x38169be6183ae62148eba,0x110121000011,[.raw 2 0x35ddff5 21 0x133022404062b012602ac230a1a78183c0e02c50d]⟩,⟨2,0xbbf22c3b7773ad73ea5c,0x2001101110001,[.raw 2 0x3f5d5fd 10 0x1340201330132013106]⟩,⟨2,0x893397e3eb79c33703636,0x121001010011,[.raw 2 0x377ddf5 27 0x533042b01be230420501d021a02160213280e020d01cd15012f02]⟩]
def pts : List (ProductTerm t40.length) := [(0x32d90a8e19f74ec315d52,0,40),(0xc25531b2b5c3a2e3a9adc,13,19),(0x1b5b0b5609b71ed85f480,13,43),(0xc553337e39020063f9308,13,50),(0xdb201f328594b421ee9ac,14,14),(0x11bebaf6956d785cacb44,14,39),(0x31f56632d01325a6af644,14,43),(0x3a1436fb149ab378f39c0,15,43),(0x2149ea63919d1862dc5d7c,15,50),(0x374cf977fda290dd7e880e,16,46),(0x13f8a6236875ad7f778cfc,17,49),(0x7f7e8d7e40bead81d8814,18,18),(0x6044d248b5428ecf8c490,18,32),(0x1afbba421ee1dea21ce32,18,43),(0x29c5b6494e8c063cb71004,18,52),(0x3c3f107e62ba3828acd14,19,25),(0x3c3f107e62ba3828acd14,19,32),(0x1bfa4da4daa9a672c03c8,19,41),(0x4a146915820fa586dee1ae,19,49),(0x555265c63f173d8a68668,20,32),(0x3f9adc0eb16d6dc81f60fc,20,35),(0x393802a3e8268448fa0f30,20,36),(0x2453daac6e13a544b637c,21,43),(0x31fe32c26d338bbb715cde,21,50),(0x1e5a1856157eaaca6668,21,52),(0x7f7e8d7e40bead81d8814,22,25),(0x23eb99c53644ca9e65c0f0,22,35),(0x2cc6793cef65f0335f42dc,22,47),(0x2701890cd461610e40b272,22,50),(0xb81b6af058549737f74a4,23,52),(0x56444fec8f7e9605d93e8,24,30),(0x814f1dd2e1aba55e7ed874,24,34),(0x4622f764ff0d30a6624d5c,25,52),(0x24aad529f101af1856d03c,26,34),(0x331eb9551ddc39a2fbadc,26,46),(0x144985e6f174a30fa53efc,27,27),(0x3041ad3e57fc046f85eaec,27,34),(0x3210c90dc499af6e65cc6a,27,51),(0x5a5899e5cc615d760ae90,29,29),(0x3570bcf5e9a5f32bd16bc,29,39),(0x42243647dbe34910eaa4a,29,43),(0x5287879bbbbdf71c9f0864,30,36),(0x20541fe166c93ca2452a52,30,48),(0x10b4485edb96735894ff62,30,52),(0x7992551b57dd7c2857214,31,32),(0x2dc4caa158992582e884e,31,40),(0x197a4b754f2c17ba4acd82,31,46),(0x10708be6a33c48099f95d8,31,47),(0x3d9d8acbbc0f0e5e6d880,32,39),(0x13c04604681bbdda0df0e,32,43),(0x9bd5fe33fe275782d94740,33,34),(0x25194dc2c15d8bd5d044f8,33,35),(0x235385e14f16cc61f9b124,33,36),(0x16ad1cacbdf479eddcfcc,33,43),(0xce3d6e396b45e4ddca888,34,38),(0x13ec953864c4f68b3a3058,34,41),(0x30884631fec943a91f906,35,38),(0x3097059fc88f1c1c2dbf2,35,40),(0x2b4a23b4a60dec2b02490,36,38),(0x3dca31c658ca1a455a3ac,36,40),(0x16119357eff0dd8bb5b4,38,43),(0x669b5d5e9de196b50b809,38,50),(0x19b03127dffcff55ca5e,39,46),(0x1c86ce9989a876269cf2a,39,48),(0xf17427b10225b11c468,39,50),(0x74c2a42a42253f65b959d,39,52),(0x1547be40a6d970181a707,40,42),(0x647c58166c0c7e0abe08,40,43),(0xde16853b83ccb20118baf,41,42),(0x23e2cf83924cff437725,41,43),(0x99b9dda9eb7f2e3c7d3b,41,50),(0x3acba9995a84fd24affb,43,50),(0x38ca7f615f96e723bd67,43,52)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 2
def width : ℕ := 108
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
theorem conclusion : AffineWireTree.Solves t40 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C01.N40

namespace W113Vega13.C01.N42
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t42.length := ⟨by decide +kernel⟩
def p : Fin 15 → CachedRows.Data := ![⟨2,0x235e0fba7973d10e889b0,0x1100100111200,[.raw 2 0x17df57f 6 0x13102012a02]⟩,⟨2,0x83eae06eff726285291e,0x2100100111100,[.raw 2 0x37df55f 6 0x13102012c02]⟩,⟨2,0xf10ca241ed48882836ec,0x1201100111000,[.raw 2 0x1f5f57f 6 0x12d02012e02]⟩,⟨2,0xcde8a03ef4ab02d1a064,0x102101111000,[.raw 2 0x37dd57f 11 0x1932012b01271907013002]⟩,⟨2,0x6507ecb7979b64e74b1a,0x1012010000111,[.raw 2 0x1df7fd5 11 0x130021932012b01271907]⟩,⟨2,0x3293b010771cdaa0059c,0x1010210001110,[.raw 2 0x1df7f57 13 0x1930012b012732241909013202]⟩,⟨2,0xc77b86adf75db2c0f524,0x1010010201110,[.raw 2 0x1df7f57 15 0x1930012b012732243223190b013202]⟩,⟨2,0xdfaf2f21fff69a18be8a,0x210011000111,[.raw 2 0x3df5fd5 6 0x12e02012d02]⟩,⟨2,0x300633f1d8a093651450,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12c02013102]⟩,⟨2,0x5f1f8b61cd6de39c61e,0x1001010121100,[.raw 2 0x1f7775f 40 0x62b012602ac230a1a78183c0e02c50d01962e062b012904d82402ac230a2101b41d02ac0c03db11]⟩,⟨2,0x1564a1d06c227f3cc6ee,0x11011020011,[.raw 2 0x3d75ff5 11 0x12b192a01291907013102]⟩,⟨2,0xb037afef38082c3e9c2c,0x1020110101100,[.raw 2 0x1fd775f 29 0x12f02042b01c3230220011e511d011c021a01160113290e020d01cd17]⟩,⟨2,0x56dffdbbd6668455a4ea,0x110101020011,[.raw 2 0x35ddff5 40 0x1962e062b012904d82402ac230a2101b41d02ac0c03db11062b012602ac230a1a78183c0e02c50d]⟩,⟨2,0x6a72b4cba275e20e9a0e,0x101101211000,[.raw 2 0x375dd7f 15 0x1932012b0127190701300224022306]⟩,⟨2,0x1299078d4dee5d872344,0x121001010011,[.raw 2 0x377ddf5 29 0x42b01c3230220011e511d011c021a01160113290e020d01cd17012f02]⟩]
def pts : List (ProductTerm t42.length) := [(0x248447a7df7b7ab932894,1,29),(0x2acd039bf2b89304de10,13,43),(0x1090460ce7d8c44ef7992,14,46),(0x1afe582f57ee11d7af6c,15,43),(0x78ea5fae164a7b6b7108,16,43),(0x286f052e72a45bb3d7e6,17,39),(0x1984abb9d294b088c424,17,43),(0xbe7ef99ca5d84964364c,17,45),(0xd5f37df69f0082b8834,18,24),(0x4ebcb6aee969cc04052,18,39),(0x2dd1944137de07a94650,18,43),(0x22821d2ea4abe492e6ac,19,32),(0x19e403c9e9440d078310,19,43),(0x2fed60aacd53bbcd5bcc,19,47),(0x1204022c0aa58b4bedd58,19,48),(0x246ddfd6a9762f8b262c8,19,49),(0x97a6f1ddff6b795ee49c,20,20),(0x113d359cd144cac08b530,20,21),(0x653f2ef106e9145920d88,20,34),(0x43757f98bd713e3eb4344,20,35),(0x72653ed0ba5132308160,20,36),(0x1b62f72d322cee5d756,21,39),(0x36d2c3ac6df6f59f543e4,21,44),(0x5c1a4a28fad0a4d725d4c,22,35),(0xae8cbcb1c0d9c019ff0c8,22,36),(0x18fd8cbf6ceb48c92ba6c,22,47),(0x36dcfb50269767ee7c6f0,23,34),(0x14358c037db6f36fea84c,23,35),(0x6f615767e29ad419145f0,24,34),(0x9307bb15f0d611c6c02,24,39),(0xb78bdae9db2210794d50,24,45),(0x29d23465f3310b421a376,24,49),(0x264a70536fb12f26f992,24,50),(0x61aebea1ac3670cb49cc,25,25),(0x25d4a7084f10d2571a5f8,25,44),(0x3a0ab7977e6590266b3cc,25,49),(0x253b0e053af8c33b31614,26,36),(0x91e22bfebfacd417aae,26,37),(0x1d422530627394110bb0,26,43),(0xfedd6fb0a42eaee36010,26,44),(0x64e41034d98bd57e2156,26,47),(0x1bea455b4b79ebac0330,27,43),(0x96cf9013a6b97d28cf52,27,45),(0x2b6e98f52fd1950f7f0da,27,51),(0x1379bdaf3e8756793d09c,28,36),(0xd5c9cb2e85596e59128,28,43),(0x57f52e423a4454538c44,29,29),(0x728ce4ebf699834a108b4,29,34),(0x29ca948333683f639a3e,29,39),(0x1962be7c290083e9fc24,29,43),(0xa2acef655b70801e8f0d4,30,36),(0xd2c6d0e5a5b0058f63fc,31,37),(0x5af8b3cefcc5e0fb6de,31,40),(0x31eb013ca584785bfc71c,31,50),(0x5aa77d07574d71a0eb0e0,32,36),(0x2063e7e7e08268cfb03bc,33,34),(0x1da3974745a39e08048b0,33,36),(0x18e8df0deaa222749fbc,33,43),(0x25a1de57b419310cda36,34,38),(0xa9fdfff9780965425ddc,35,44),(0xd7940212118a8381eec5c,35,48),(0xbd36b0927245cd966024,36,41),(0x1196cee19d3b00ab9dd,39,42),(0x1c21d9827553e0c6eef2,39,48),(0x178ada65a159f2ab2212,39,50),(0x1a880c97853816be341b,40,42),(0x45e427253d16fd910a0,40,43),(0x1949d8083b8e6d5002ce,40,50),(0x403323b9a9338863b8e5c,42,44),(0x8d01943b78bcfd06b62a,42,45),(0x49e7a15a5f0c524934,43,43),(0x76619be36c456561a02a1,45,46),(0x568fba698cc395693834d,46,48),(0x1100af3535f0bb61204d31,46,51),(0x23d0d823f97f24b7f4827,48,49),(0x1d158559a38989de5cbf6,49,49),(0x989d5295b19417b80eb3a,50,50)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t42 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C01.N42

namespace W113Vega13.C01.N43
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t43.length := ⟨by decide +kernel⟩
def p : Fin 22 → CachedRows.Data := ![⟨2,0x13a66b47bd247e689af24c,0x1100100111200,[.raw 2 0x17df57f 6 0x13102012a02]⟩,⟨2,0x30182460899160e8686ec,0x1102100111000,[.raw 2 0x17df57f 6 0x12d02012a02]⟩,⟨2,0x58af89aaffd37d311964,0x1001102111000,[.raw 2 0x1f5f57f 23 0x3233022b02273224051d051b0518051405123213012e02]⟩,⟨2,0x131bda77edd7b00eb061c,0x1201100111000,[.raw 2 0x1f5f57f 6 0x12d02012e02]⟩,⟨2,0x1e8ac581ae6580b2b9a64,0x1101200111000,[.raw 2 0x177f57f 8 0x12d02012a022404]⟩,⟨2,0x5ef4a096201ccc6e40734,0x1010210001110,[.raw 2 0x1df7f57 13 0x1930012b012732241909013202]⟩,⟨2,0x7b4ae37ae5a388033a4c4,0x1001001210001,[.raw 2 0x1f7ddfd 25 0x13302052b01fa22361e021d021c341b041a3610020f028913]⟩,⟨2,0xcb54283ea9f7e6eeb9e58,0x1001001120001,[.raw 2 0x1f7d7fd 27 0x133025f2e042b0221021e281d021b021a28182810020f020d6917]⟩,⟨2,0x28549295960bea5750d88,0x110012000111,[.raw 2 0x35f7fd5 23 0x12e023233022b02273224051d051b0518051405123213]⟩,⟨2,0xa390fbcaeebee6e38ab38,0x1001010121100,[.raw 2 0x1f7775f 38 0x62b012602ac230a1a78183c0e02c50d01963301962e062b012902ac240a21781d3c1002c511]⟩,⟨2,0x172fa75f81ce0d07b3900,0x12011000111,[.raw 2 0x3df5fd5 6 0x12a02012d02]⟩,⟨2,0x27fe1414171d4e7ee29b0,0x2111010000111,[.raw 2 0x3577fd5 17 0x130012e012d061933012b012732241909]⟩,⟨2,0x589731ebd9656f8b862e4,0x1101002111000,[.raw 2 0x177f57f 17 0x1933192e192d012b0127190b012a022404]⟩,⟨2,0x338984194bacb0fc2aa44,0x2110110001110,[.raw 2 0x35d7f57 17 0x1930192e192d012b01273224190d013302]⟩,⟨2,0x3635a961bdc681afbad48,0x110110201110,[.raw 2 0x35d7f57 25 0x52b01fa22361e021d021c341b041a3610020f028913013302]⟩,⟨2,0x2e802b3800a918a313ed0,0x101102111000,[.raw 2 0x375f57f 22 0x1932012b0127190719331930192e012b01273224190d]⟩,⟨2,0x143f26695fa547932c5ac,0x101101210001,[.raw 2 0x375ddfd 15 0x132021930012b012732243223190b]⟩,⟨2,0xf990af95066a1a3a5ca0,0x110101020011,[.raw 2 0x35ddff5 38 0x1963301962e062b012902ac240a21781d3c1002c511062b012602ac230a1a78183c0e02c50d]⟩,⟨2,0x64b593170c10e844b1810,0x1020110101100,[.raw 2 0x1fd775f 29 0x12f02042b01c3230220011e511d011c021a01160113290e020d01cd17]⟩,⟨2,0x16f916a3394c7c9d008ac,0x120011000111,[.raw 2 0x37f5fd5 36 0x12e0203f43301fa3005ee2f02932d1e2b0129132703c2220a2002ac1d0a160a14068719]⟩,⟨2,0x40ec35b1bfe381c94b9e4,0x11011020011,[.raw 2 0x3d75ff5 11 0x12b192a01291907013102]⟩,⟨2,0x80ed977a928969f93e06c,0x121001010011,[.raw 2 0x377ddf5 29 0x42b01c3230220011e511d011c021a01160113290e020d01cd17012f02]⟩]
def pts : List (ProductTerm t43.length) := [(0x11ae2faa88ed8eb5732b8,1,41),(0x1d7492d179a627d6e377e,13,43),(0x11ae9979c418bca22a8c08,14,14),(0x22b1b00d58b9b2d5f5380,14,16),(0x2547bd0d7777c78bdb55a,14,43),(0xa598631eddb2f8cfd3ef0,15,31),(0x19a5a43e547bb5cbd765c,15,43),(0xbb3a28221c55fd44a433c,16,16),(0x1a47c6af9b8527aaf1d68,16,43),(0x1e8a81c92009aff735f060,16,48),(0x7a168996843b73a7d8eb0,17,45),(0x105084988d13dc082997a,18,43),(0x27b6ac8c3d15bcaf3854c,18,51),(0x2d0e26b3214616ad731c8,19,29),(0x14962140128c3eb3f1e68,19,32),(0x2ac5d0bcd2582bea1eafa,19,43),(0x71fe6a5c4a91255b3fcd0,20,34),(0x276ee814b52f572a73cc30,20,35),(0x750aa2302b14234258fec,21,51),(0x11717fecb37a262c2c578,22,25),(0x18bf1870dfdc72c959fb60,22,36),(0xa849472b38692bc1c1488,22,44),(0xdaba3d2d88d188e8ac4c4,22,47),(0xadb53994943e58f20ddc8,23,34),(0x2f49739f468acf5e422450,23,51),(0xa273c1cb7ea0e0480e600,24,24),(0x9b1c75e0f6af9428cc58,24,26),(0x26be98503bfc214602ec8,24,30),(0x390110d7761fb8e1c08f8,24,34),(0x4abf774f286c4d0797cd18,24,35),(0x15011de5eb643c589954,24,39),(0x14962140128c3eb3f1e68,25,25),(0x1e3a251a5e24fd7d90034,25,39),(0x1fd8915f5408ee785aac10,25,48),(0xc53230c8625d2a820278,26,34),(0x138b1c17dc2f81e6b3eac,26,43),(0x143d74b876d840e87605ec,26,48),(0x8bde4174db02664d1c99c,26,49),(0x7ad8ca9add29d173f5064,27,27),(0x51abac436f57401965330,27,30),(0x751c028723aec3aefd9f8,27,31),(0xde2a337249aec4b251a4,27,40),(0x1c68a4ccb25fce347084c8,28,36),(0x96d22509de641a18df7e8,29,29),(0x4330982981d801e8d9480,29,30),(0xec63e14ff4edeb6f4708,29,32),(0xd70faaff32063a65bab8,29,39),(0x1a8d9a9629fc558c828e90,29,50),(0x23c7369940ac344411f38,30,43),(0x7f40fc444617012621f4,31,40),(0x74321b0b6e54270b7b7c,32,39),(0x25d9022bfa402532716588,33,34),(0xe5a196b3798e1851d820,33,43),(0x4cf69359a140c3ac70b84,34,38),(0x74276949e1b4b5474fc54,34,39),(0xa7b974056adc01f3fac14,34,41),(0x2628a2f852a71e891eec0,36,38),(0x73340796f7fdec6b068b8,36,39),(0x2962a35da64cd2e827d4,36,40),(0x1a1ad16f2c8ca9e0b28fa,37,39),(0xc59c431cf1fe3a7d578,39,39),(0x468e33fa45cee3f93b052,39,42),(0x9f928a09c15c2dc6710,39,43),(0x99928da8b5a9c065f45a,39,47),(0x55102274d75f9a79c631,40,43),(0x1519cf2c1cfa209a47bd4,40,48),(0x2683a01edb6e2788b2ae,41,42),(0x25b1607a2e1096206ac38,41,48),(0x2aade4f5d6aaf4e6f89598,49,49),(0xf6d5d4f3d59992560c51,51,51)]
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
theorem conclusion : AffineWireTree.Solves t43 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C01.N43

namespace W113Vega13.C01.N44
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t44.length := ⟨by decide +kernel⟩
def p : Fin 15 → CachedRows.Data := ![⟨2,0x5581c6011e061e9c,0x1102100111100,[.raw 2 0x17df55f 8 0x12d020204013102]⟩,⟨2,0x8b913adce1a724fa,0x1100102111100,[.raw 2 0x17df55f 31 0x502e032b02ac24018c230420021a021902125c11021001a00c01eb17013102]⟩,⟨2,0x3d659718b7e29b4a,0x12011000011,[.raw 2 0x3df5ff5 8 0x13102012d020204]⟩,⟨2,0x79fa4f1dae1f588,0x11012000011,[.raw 2 0x3d77ff5 31 0x13102502e032b02ac24018c230420021a021902125c11021001a00c01eb17]⟩,⟨2,0x8a7ae62a3c73aff8,0x1100120111100,[.raw 2 0x17df55f 37 0x2b12e01e12d032b02ac24018c23021a02195a18021202110210040f018c0c01eb1b013102]⟩,⟨2,0x2373c3ca880b5254,0x12011000111,[.raw 2 0x3df5fd5 6 0x12a02012d02]⟩,⟨2,0x70e86f13760fe0fe,0x210011000111,[.raw 2 0x3df5fd5 6 0x12e02012d02]⟩,⟨2,0x46e8823f4ddee318,0x10211000111,[.raw 2 0x3df5fd5 8 0x12a022404012d02]⟩,⟨2,0x50d30c17e243cb8,0x1001010121100,[.raw 2 0x1f7775f 40 0x62b012602ac230a1a78183c0e02c50d01962e062b012904d82402ac230a2101b41d02ac0c03db11]⟩,⟨2,0xf9fff91e74f2ea96,0x1021010000111,[.raw 2 0x1f77fd5 28 0x130023231192e4b2d192c022b01280127019624642328200a1d7d17]⟩,⟨2,0x24451a113270cf30,0x120101111000,[.raw 2 0x37dd57f 28 0x3231192e4b2d192c022b01280127019624642328200a1d7d17013002]⟩,⟨2,0xaf65c22466d3f56,0x1020110101100,[.raw 2 0x1fd775f 29 0x12f02042b01c3230220011e511d011c021a01160113290e020d01cd17]⟩,⟨2,0xb9a28368f6373040,0x1001120111000,[.raw 2 0x1f5f57f 21 0x3231322d012b012832240a191e180a106411012e02]⟩,⟨2,0x338eb66344623ca,0x110101020011,[.raw 2 0x35ddff5 40 0x1962e062b012904d82402ac230a2101b41d02ac0c03db11062b012602ac230a1a78183c0e02c50d]⟩,⟨2,0x76a5d5f1ed4ea94,0x110121000011,[.raw 2 0x35ddff5 25 0x131012e012d022408062b012602ac230a1a78183c0e02c50d]⟩]
def pts : List (ProductTerm t44.length) := [(0x19fb9c07a8e8087a6,2,39),(0x1540c2e172d338cee,11,46),(0x638a91d6d553c3cb0,12,22),(0x1e8ac4a723bdc9a4,14,14),(0x6412fe904106512,14,43),(0x15ed28d980d2ac550,14,48),(0x117c6486472514d9,15,43),(0x1a9bcc15f694160c,16,43),(0x17126156c47ad78,17,17),(0x276f63d6109e583c,17,19),(0xd1d00b0a70c17654,17,35),(0x14da9d4f7a057d06,17,43),(0x11303b6edfa03f60e,17,45),(0x52da6c4dcee4e3cc,18,19),(0x671d6cc688c4794,18,25),(0x13214acc5daa0ca14,18,35),(0x830139926719110,18,43),(0x101c98ff055eb2f2,18,44),(0x402a05d5db431518,18,48),(0x20f70def03bd9b0c,19,19),(0x20f70def03bd9b0c,19,23),(0x9f3fe973ce41e7d0,19,25),(0x1912beb5a5ab6c70,19,26),(0x65a725b417674014,19,28),(0x14353ab365af92d0,19,30),(0x73a290646043af38,19,32),(0x145eec67647d71f8,19,39),(0x42e301626164c82,19,41),(0x1354a7b26094ee19,19,43),(0x1524ddec3e55e2ff8,20,35),(0x4ff4ab98ca92b52a8,20,36),(0x6df0c4d43b875a388,21,35),(0x33e84797912947b0c,21,36),(0x5c24c5a4722b4e9,21,43),(0xa1a6182fc487970,22,25),(0x2db0fdfa329d8c360,22,35),(0x10a842d74a19e4724,23,34),(0x21fe47743b703055c,23,36),(0xeb7d72c7f160f8de,23,49),(0x108c384f64d4c104,24,24),(0x398f68686b1264368,24,34),(0x1f6ef8ed2540e930c,25,36),(0x299b4fd83366b5d34,25,48),(0x7d83282cfbc6928e8,26,36),(0x2cbc3c83923498d9,26,43),(0x2099f39d4015bb648,26,45),(0x2618dff0e19d4f72a,26,48),(0x82b09a59cdc0fb7c4,27,34),(0x17b344ba4ae550290,27,45),(0x27d185be8e238d9fc,28,34),(0x548344b407d6c6648,28,36),(0x253fdaa4b3c95fd5,28,43),(0x36763575f7919bb3c,30,34),(0x289073af596017ee0,30,36),(0x12d42227e3a6dad9,30,43),(0x47ae9141946e866c,31,34),(0x142097473b262b970,31,45),(0x3b96e84d445c920d8,31,46),(0xc261277e16b3065c,32,34),(0x1317af2a24ad52b54,32,35),(0x6c79cd6642fa317e8,32,36),(0x8aaf82daec38ff2,32,43),(0x1f85b2d8a426435a8,32,49),(0x223ca265415d471f8,33,36),(0x4c95f590cf45c4cc,34,41),(0x67096f32e6058bda,35,43),(0xe1159017c60e3ac,36,41),(0x1929012d7f132ac8,39,42),(0x8070fe216769401,39,48),(0x2ad4b8a79dfc083,41,43),(0x4039e3b8a384064c6,42,45),(0x241ba6c1c76ececa6,45,46),(0xdf3e03d8611c665c2,49,49)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 2
def width : ℕ := 89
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
theorem conclusion : AffineWireTree.Solves t44 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C01.N44

namespace W113Vega13.C01.N46
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t46.length := ⟨by decide +kernel⟩
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1d0c3c0565a6a48afa,0x1100100111200,[.raw 2 0x17df57f 6 0x13102012a02]⟩,⟨2,0x8a914ab92d602d7a,0x2100100111100,[.raw 2 0x37df55f 6 0x13102012c02]⟩,⟨2,0x790e1c956ec39b62,0x1100102111000,[.raw 2 0x17df57f 8 0x130020c04012a02]⟩,⟨2,0x1dd73f5d13183b3ff0,0x100102111000,[.raw 2 0x37df57f 8 0x13002012a020c04]⟩,⟨2,0x163d34a128ce331182,0x100101211000,[.raw 2 0x37ddd7f 10 0x13002012a0222020c06]⟩,⟨2,0xa94b5d8051061e4f4,0x1201100111000,[.raw 2 0x1f5f57f 6 0x12d02012e02]⟩,⟨2,0xcb278eef3dcbb2f46,0x11012000111,[.raw 2 0x3d77fd5 8 0x12a020130020c04]⟩,⟨2,0x10598dde9401dc846a,0x110101020011,[.raw 2 0x35ddff5 40 0x1962e062b012904d82402ac230a2101b41d02ac0c03db11062b012602ac230a1a78183c0e02c50d]⟩,⟨2,0x18b490cc13200f5ca,0x1001010121100,[.raw 2 0x1f7775f 40 0x62b012602ac230a1a78183c0e02c50d01962e062b012904d82402ac230a2101b41d02ac0c03db11]⟩,⟨2,0x735a9dc81f7fa8cdc,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12a0222020c06013002]⟩,⟨2,0x194d2f3e587a11f336,0x1020110101100,[.raw 2 0x1fd775f 29 0x12f02042b01c3230220011e511d011c021a01160113290e020d01cd17]⟩]
def pts : List (ProductTerm t46.length) := [(0x4533dade221641342,0,41),(0x5d3a29f02af2adf29a,0,44),(0x36cbc1227947fb0f12,11,43),(0x3bcf9d5f080373a52e,11,46),(0x7880c9a3df158e8bbc,13,36),(0x2a27bb750082578bf4,14,14),(0xba4bd90e1138d1d8,14,25),(0xfb77864e583ef50bc,14,36),(0x47b5d4299981cf852,14,43),(0x1c1ca9c4bcd5776332,14,45),(0xdfbedbab6c239000,15,43),(0x33d64b5446b99aef8,16,43),(0x10cf412049746382c,17,17),(0x2134fb8cb45ddcbc,17,39),(0x8fe1423c4f7feef6,17,43),(0x2b4d6759de2e0e362,17,48),(0xd429d595b7d557034,18,24),(0x3c2da71d85e1a7810,18,25),(0x40e65205ea5f1932f0,18,34),(0x8b295a01ac6e58ee,18,43),(0x18c2f71fc1c4310c2c,18,44),(0x12b0df2ad833cdf36a,18,45),(0x403bbfa5ef2069208a,18,48),(0x2b06854a2f7af2a08,19,29),(0x112721d35666b4e08,19,32),(0x2fda7b973ae9dfdc5c,19,34),(0x6794b8f25ce07ba8,19,39),(0x2c451fe1c2bad4e86,19,43),(0x238639f880115772,19,48),(0x13c3ec1e6b76bea6ea,19,49),(0x4a94db9ceb5da6374,20,21),(0x6be33ce90a2d69d8c,20,22),(0xf64af2a54e59ec410,20,29),(0x4f5aaa952a151e7e30,20,34),(0xfcf67b2d98b434f78,20,42),(0x184f1c21a5c469c6c,21,21),(0x1773f53ee06babf1c,22,29),(0x8c9aaf8ac77d5a85ec,22,34),(0x9cbe5a1108929fab80,22,36),(0x15e6a54d1cdd9e06f4,23,34),(0x16fb8ad2552688e4c0,24,24),(0x155016fce4e997f80,24,25),(0xd564c2b51e1aac32b8,24,35),(0x8a9f2c062c44b4a9c,24,45),(0x1a7cf0f202e1f48ffe,24,49),(0x15b66e4d4a915aa88,25,25),(0x74bad8fed110940,25,40),(0x6bb475c2d478f9e02,25,49),(0x9d0b357d8603bbbfb8,26,36),(0x271a699ebd22e9628,26,43),(0x16644e4b76f0ee3358,26,44),(0x2d4190059ae60924c,26,45),(0x29d599700acfdecf00,27,27),(0x30e30728186aacaf0,27,43),(0x86f973cdc75e3b3836,27,45),(0x6e6813652a026f3616,27,46),(0x2445049df5b8ec7002,27,48),(0x31933aebff93dc494c,28,34),(0x43c4cdf7e6fbb3672,28,43),(0xdcb893d0b6707e466,28,48),(0xa1dbaafb24982e5a0,29,29),(0xadc18feeaf0c56640,29,34),(0x1cfb8b6c399ca93c70,29,36),(0xd7ca62d699b0c23a0,29,42),(0x2affb6523555f00d3a,29,48),(0x224e8f7fbc22179450,30,36),(0x62e53882a34932f844,31,34),(0xda4918191692377be,31,46),(0x143904c210f493c5024,32,36),(0xcd97d249ac1c026f8,33,34),(0x3330d1fe7bb41f612,36,39),(0x6502f669269f6d965,39,48),(0x21d420620e7ff7683,39,49),(0x1f239358a4c6398589,42,44),(0x602e5742fe3c7a7a,43,43),(0x1ff0d06a617f7bdbe,43,46),(0x4f6f146d327be702,43,49),(0x29d3ce06dd6b4d8cbf,45,46),(0x1dadbc0e557648b2d,45,49),(0xd1563b08f85da5de5,48,48)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t46 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C01.N46

namespace W113Vega13.C01.N47
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t47.length := ⟨by decide +kernel⟩
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1962e786812eca82ba4,0x11012000011,[.raw 2 0x3d77ff5 31 0x13102502e032b02ac24018c230420021a021902125c11021001a00c01eb17]⟩,⟨2,0x799220d4ab7c2a84,0x1102100111100,[.raw 2 0x17df55f 8 0x12d020204013102]⟩,⟨2,0x328d0103320369dee60,0x100101211000,[.raw 2 0x37ddd7f 10 0x13002012a0222020c06]⟩,⟨2,0x31ce17fbc49877d4c28,0x100102111000,[.raw 2 0x37df57f 8 0x13002012a020c04]⟩,⟨2,0xff326eb26f3daa050,0x100102111100,[.raw 2 0x37df55f 8 0x130020204012c02]⟩,⟨2,0xd8e26157d709484f0e,0x1100120111100,[.raw 2 0x17df55f 25 0x1e30732e3c2d012b3c243222021a2218020f6e0c5a15013102]⟩,⟨2,0xbbaf3c6f517cb26300,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12a0222020c06013002]⟩,⟨2,0x1181b6673f05315346e,0x1201100111000,[.raw 2 0x1f5f57f 6 0x12d02012e02]⟩,⟨2,0x1847dd271b6ef0e034c,0x110101020011,[.raw 2 0x35ddff5 40 0x1962e062b012904d82402ac230a2101b41d02ac0c03db11062b012602ac230a1a78183c0e02c50d]⟩,⟨2,0x1b9959b4a03a71e9d90,0x1001010121100,[.raw 2 0x1f7775f 40 0x62b012602ac230a1a78183c0e02c50d01962e062b012904d82402ac230a2101b41d02ac0c03db11]⟩,⟨2,0x14c4e68d5db0bae455a,0x110021000111,[.raw 2 0x35fdfd5 21 0x12e023231322d012b012832240a191e180a106411]⟩,⟨2,0x2c8357dfd3d0ed5291c,0x1020110101100,[.raw 2 0x1fd775f 29 0x12f02042b01c3230220011e511d011c021a01160113290e020d01cd17]⟩,⟨2,0x8648dfdaa83fcacb2,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12c0222040130020204]⟩]
def pts : List (ProductTerm t47.length) := [(0x3500badbea6a364ea3c,0,24),(0x4868489f29e6963888,0,25),(0xb8750c5a8d5820e0f2,0,41),(0xc861c6e8693289d9e0,2,32),(0x13bf4df2e02f1738600,2,39),(0x47139d8b80af8339fd0,12,19),(0x55b091f8856aea4d7b8,12,22),(0x39f108edb03dd08b97c,13,36),(0x3db300c34c9b9008728,14,14),(0x22a359f6c7360168c6c,14,24),(0x68d34e1cc096e4cea8,14,26),(0x774db8b9ca3569263e,14,43),(0x5243d87647811b7dfdc,14,45),(0x1ef71ca7833b7f34a4,15,43),(0x2923ee8833eaa0636b4,16,36),(0x6d6b094e70022daf76,16,43),(0xa56f7ba97eacfb81e0,17,17),(0x1ab5bf44773f2d7e2e0,17,48),(0xbb6bfb09e39eebf0c4,18,24),(0x18ac31bfc9b5e0dde8,18,25),(0x8c82709447e0861fa28,18,34),(0x27b1b80355588cea230,18,36),(0x4984a9035ca0a4c118,18,43),(0x61e2a0af0d39fd4708,18,45),(0x28138e2e7b7081f860,19,19),(0xa3c981ffe61003f044,19,29),(0x28138e2e7b7081f860,19,32),(0x456efe2831fcf1a14b4,19,36),(0x3ea5858ec0c8f4048,19,39),(0xf9e6a7f139a75a66de,19,45),(0x2340582131df90f644,20,29),(0xefa458ab5fcdaafd5b4,20,34),(0x5ea25b1dd5d5821ca0,21,22),(0xde36b6fdcd4bb401954,21,36),(0xa4b59cb52902ed65d4,22,25),(0x162a7041c2b7fcb0d268,22,34),(0x1ba23baee347ea61e9c4,22,36),(0x43e51318f0b83990dd0,23,34),(0x2ca0fd52cd6b266a5a0,24,24),(0xd7bf3e4d10d79457b8,24,25),(0x9d802e8197d4cb32298,24,34),(0x5cd12a2944ee6bbb2cc,24,35),(0x13037cfde55817182,24,40),(0x1a01aeb5d55a0365696,24,49),(0x61c4aac2420a410dae,26,43),(0x4e6e3ed7aed9d2a18,27,27),(0x1174077c71b6349b568,27,29),(0x86aa9745203d644c00c,27,34),(0x27ea49adc34e8a1ffa4,27,46),(0x12af0a6af2c4383bd00,27,48),(0x1f3cd4fe2734eb4cdbc,28,34),(0x267dc6dee829480106,28,43),(0x170ea18b51ab041c1e4,29,29),(0x1696daf4872f21c827c,29,33),(0x34d5e2f135092d10a78,29,34),(0x215dc67530e1ab4790,29,39),(0x48c95cd06e5e6ff44e,29,43),(0x326c0691254512a796,29,48),(0x23cac9e131a5ef4b54,31,43),(0xe08c24affcc46f9edb4,31,45),(0xcf12ba8e2d65a33cefe,31,46),(0x14059edca36ea6001ae8,32,36),(0x15e368c76c57873f470,33,34),(0x79041833fd08ff3b000,33,36),(0x17ae39cb9172158d16,33,43),(0x14555fe3c6b7181a26e,34,43),(0xdaaf82ca0f232fae90,36,39),(0x248acdaa7f81945c78,36,40),(0x36e14b5968244971d,40,43),(0xdbee9597c8b649d2,43,43),(0x955b98006ee5ac7f32,43,46),(0x4cc1f4b2561a747419,45,45),(0xfb7beac92ea6e68ffbf,45,48),(0xd25b53308011f25bdf7,48,48),(0xf9e20eca4da9da2cccc,49,49)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 2
def width : ℕ := 98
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
theorem conclusion : AffineWireTree.Solves t47 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C01.N47

namespace W113Vega13.C01.N52
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t52
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t52.length := ⟨by decide +kernel⟩
def p : Fin 12 → CachedRows.Data := ![⟨2,0xffad706fd034ff3124f4,0x10110201100,[.raw 2 0x3dd7f5f 28 0x13002072b02de230420021e041a02160192130212480e040d02ed15]⟩,⟨2,0x675006f88229ef9f60968,0x20110101100,[.raw 2 0x3fd775f 23 0x13002012b2d230120131d011601130a0e010d5f0c3213]⟩,⟨2,0x1a1b9a9abc2bf7dd009b0,0x10012000111,[.raw 2 0x3df7fd5 19 0x12d02032b022701261925141314120a117d0f]⟩,⟨2,0x26cae5b5e305abb32b686,0x1020110101100,[.raw 2 0x1fd775f 31 0x130020c04042b01c3230220011e511d011c021a01160113290e020d01cd17]⟩,⟨2,0x1c19df5b1786b47fa7fd4,0x1000110121100,[.raw 2 0x1fd775f 50 0x52f052d012b6e243223021918180211020f080e0a0b4117042b01c3230220011e511d011c021a01160113290e020d01cd17]⟩,⟨2,0x42fc4981bc68bdd371d52,0x1101102111000,[.raw 2 0x175f57f 19 0x32b022701261925141314120a117d0f012d02]⟩,⟨2,0x198aae55a38bd884ef6da,0x1121001010011,[.raw 2 0x177ddf5 23 0x12b2d230120131d011601130a0e010d5f0c3213013002]⟩,⟨2,0x8eadca2fcf4198531a684,0x10010002111,[.raw 2 0x3df7fd5 19 0x13102032b022701261925141314120a117d0f]⟩,⟨2,0xa8be62c207c3e09dd838,0x1101001210011,[.raw 2 0x177ddf5 28 0x72b02de230420021e041a02160192130212480e040d02ed15013002]⟩,⟨2,0x75b2084d4e4aed3343d0,0x1001010121100,[.raw 2 0x1f7775f 32 0x62b012602ac230a1a78183c0e02c50d012b78243c230221181d0a0e020d410f]⟩,⟨2,0x110255396724488abb9e,0x110101020011,[.raw 2 0x35ddff5 32 0x12b78243c230221181d0a0e020d410f062b012602ac230a1a78183c0e02c50d]⟩,⟨2,0x15dd65dd5c9c0dddeec5e,0x111001020011,[.raw 2 0x357dff5 50 0x42b01c3230220011e511d011c021a01160113290e020d01cd17052f052d012b6e243223021918180211020f080e0a0b4117]⟩]
def pts : List (ProductTerm t52.length) := [(0x96911809a6661a7881068,11,15),(0x60cb6adbcce6ef8711628,11,16),(0x297813f56935b69f54908,11,25),(0x8cbcd5fe1288c2170016c,11,30),(0x7b8f18efe09b7bb1e98b0,11,31),(0x441b0f95f31b9fcf06a4,11,41),(0x24ffa6df1114655a1ebd8,13,14),(0xa92b72a96781690281138,14,14),(0xd8d6b9e6488e3aa25934,14,15),(0x77a0bcb982b245f8c40c,14,24),(0x45bbb4e0b713e0d8f74fc,14,25),(0x238f26b43d040bb47223e,14,43),(0x54957118ab841f3da334,15,17),(0x4a1cbefccf1444c014e,15,43),(0xa4d3c2f44f303fa1af10,16,31),(0x28bdf8d933dd1e48b644c,16,45),(0x4e7ddb13f93679c79e3a0,16,49),(0x6c20ac840714e0f295c84,17,24),(0x57070bbab3f30c40088dc,17,29),(0x11ced3b52ef3fe2f7a0eb8,17,36),(0x74f172b63f32c353fea2,17,38),(0x119e009a5f11a0c78020a,17,39),(0x4581918f6e32d0f2a964,17,41),(0xbe42be1a27f392a33338,18,29),(0x485c3f9993e49cfa032b8,18,36),(0x380f7d72c50ddc114428,18,39),(0x8d9b7d9c70028a359b26a,18,44),(0xa298172a8e81048f19c92,19,49),(0x89b744463928a7c5fc68,20,45),(0x132e0e96181da9354d19e0,20,46),(0xa7a6e5bb2eebca1b9af2,21,43),(0x375535cc3e7db511c542a,21,46),(0x26b8977b8a9a16e5add46,21,48),(0x155975650943be8d984324,22,36),(0x97eaa0a65c67d1c239fe0,23,34),(0x4fa6bfb6ac1cc0c6ef4f4,23,35),(0x2d021b8b62b859497978c,24,25),(0xf9b98ce13afdba42817c,24,32),(0x328578740711e24c7cb5f0,24,35),(0x274d3a7d96bca3db3bca,24,38),(0x9294ff5b26acc93d6610,24,43),(0xe825b70d688c24cf3ac8,25,34),(0xd1e41802eced020766e4,25,35),(0xfec256411b266012cee0c,26,34),(0x5064773c374f7d295ec,26,43),(0x8b8ea32c5a9a1c87e3404,26,45),(0x775ea715248f967abde,27,43),(0x20900d5e8d5b65e2ae66ca,27,45),(0x30ebe7db515df0045a4b4,28,36),(0x14c034e1f5c0a65eea604,28,44),(0x2d097dfc3f981e15b49f4,28,48),(0x575e93646feaedcd9c130,29,29),(0x322ef030ed38fe8f590c,29,39),(0x3879fbea43e8b070e3efa,29,46),(0x16c519b1a769f792e8e62,29,48),(0xc4778b3e1bc46b12c270,30,34),(0x9ad50ba1182e163ce413c,30,35),(0x7d3dc82010465feb622ba,30,45),(0x673d78f019f4613729216,30,49),(0x22298e6bf2efb16d2b4110,31,34),(0x8bbd0e168f91e56d3f8e,31,43),(0x2a3646a186f397c94dac,32,39),(0x9bd62767445398077c7a8,33,36),(0x98e16416d078a2442a06,33,43),(0xec412864f39a45a49154,33,49),(0x16af06279b3de839b1204,35,39),(0x165f2d2de8ec1241b6cc6,35,40),(0x953f6287f229e85dc488,35,41),(0x1e88b9d09c4646ff3872a,36,38),(0xeaec826d5795c01348,38,43),(0x3abe75ed80b1f8441835,39,45),(0xf6d4f2a4073e1a9b66cc,39,48),(0x59b262513b49601ba04,40,40),(0xf3ded4996393c8994b6,40,43),(0x6ffea0993112a1d65555,41,45),(0x137f7cb84faccb30825b8,41,49),(0x16a9b35556dcc0d79745,43,43),(0x51b1443ba83c5695f2c3,43,46),(0x34859e8ff4b85c9073726,44,44),(0xfb6270e43feaebf6b7aa,49,49)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t52 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C01.N52

namespace W113Vega13.C01.N53
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t53.length := ⟨by decide +kernel⟩
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1364103dfb0e99ae45b2a,0x1101102111000,[.raw 2 0x175f57f 18 0x1931062b0627052632133c1202ac0d012d02]⟩,⟨2,0x1364b6ab8f4652d97eb4,0x10012000111,[.raw 2 0x3df7fd5 18 0x12d021931062b0627052632133c1202ac0d]⟩,⟨2,0x4e959b440373c93664a2,0x10010201110,[.raw 2 0x3df7f57 15 0x192d012b0127322219090131020004]⟩,⟨2,0x29ece5acce233288f80c,0x10110201100,[.raw 2 0x3dd7f5f 28 0x13002072b02de230420021e041a02160192130212480e040d02ed15]⟩,⟨2,0xd4b1755ca26ddef33922,0x20110101100,[.raw 2 0x3fd775f 23 0x13002012b2d230120131d011601130a0e010d5f0c3213]⟩,⟨2,0x18b1ad3fb062c1a4a55c,0x10012001110,[.raw 2 0x3df7f57 13 0x192d012b012719070131020004]⟩,⟨2,0x577d1cdacca68fcfa7c8,0x10010201111,[.raw 2 0x3df7f55 24 0x2ac2d082b032704d822281f0a1e3216281202c511013102]⟩,⟨2,0xaabed81358533280e85e,0x10012001111,[.raw 2 0x3df7f55 21 0x2ac2d092b0427321f28160a15281202c50f013102]⟩,⟨2,0x1a192a9b77db40fd6632,0x2010010001111,[.raw 2 0x3df7f55 6 0x12f02013102]⟩,⟨2,0x5eef807b9b3e7dac282a,0x1101001210011,[.raw 2 0x177ddf5 28 0x72b02de230420021e041a02160192130212480e040d02ed15013002]⟩,⟨2,0x13761dd5911d2260ff2,0x1001010121100,[.raw 2 0x1f7775f 32 0x62b012602ac230a1a78183c0e02c50d012b78243c230221181d0a0e020d410f]⟩,⟨2,0x357aa62874733792b63c,0x1121001010011,[.raw 2 0x177ddf5 23 0x12b2d230120131d011601130a0e010d5f0c3213013002]⟩,⟨2,0x27f4c3477474c4793e28,0x110101020011,[.raw 2 0x35ddff5 32 0x12b78243c230221181d0a0e020d410f062b012602ac230a1a78183c0e02c50d]⟩,⟨2,0x35616c34273e0ff1ac6,0x121001010011,[.raw 2 0x377ddf5 31 0x42b01c3230220011e511d011c021a01160113290e020d01cd170130020c04]⟩]
def pts : List (ProductTerm t53.length) := [(0x366b356b813aa0c2558,11,27),(0x844412d5c43677988648c,11,31),(0x399a394a8b45c74d07e8,13,14),(0x1555a4b0a0e3f2f4182,13,43),(0xfad85ea424c58f8cf4ec,14,14),(0x415495842acbb4d8d948,14,16),(0xb6fca2642a6ac46868c,14,25),(0x6a715ec7eccc1db33fe8,14,27),(0x3866db7c4b180e3a6926,14,43),(0x5e573c4b17abfc95edc0,15,27),(0x1a1caf51ccc74d9e933c,15,31),(0x136bfe28aa2a7368fff4,15,43),(0x3df602d2e08e09d1aa20,16,47),(0x1cd0518d98c9fe5d78c,17,19),(0xa0e0005f4aad704f605c,17,20),(0x26ccbd4b26e9201815b0,17,24),(0x20af0ee53503ad802588,17,29),(0x547185b45b3b04984a,17,39),(0x100787bd9c5b3a5d4d8fa,17,49),(0x261685567e7b08c108bc,18,25),(0x119de329ef14987b2fd0e,18,37),(0x33fc407278e93cb5eba,18,40),(0x113de4a40511b5fc5c8be,18,44),(0x1013326ed00fd517c8902,18,48),(0x2359ab68e9f200cb1ce56,18,49),(0x267c9b1f7f8373cfcba4,20,32),(0x308b66a659bc6d48f89aa,20,46),(0x2437149b11ab5053dd02,21,43),(0x171fdefd1abe1f04d2d5c,21,46),(0x1ab6f224385c25f9e7a54,22,36),(0x3f0eaa99c1fb0f2cdb58,22,44),(0x17c0df683ba72adc4880,22,47),(0x73b5ef8e9d925c6a343c,22,48),(0x4c2435c7ae1bf5a9a128,23,35),(0x5cdb5490f0eb70519ea,23,43),(0x1dd3816bd1aa5b6ba1b0,24,32),(0x52df85442e98812fb5c48,24,35),(0x23f12fd1c38fce0391d8,25,26),(0xc153c30dda9d3531fc84,25,35),(0x1ad37ea01135c2315cd54,26,34),(0x4f4884a8016b40d207a,26,43),(0x7cc0fd7420c68e81fa0e,26,45),(0x1205044b92bf84ae15fe,27,43),(0x9b59db3f745f5b856e09a,27,45),(0x28ffc7f2852c721c58bba,27,49),(0x687b50d4c10adb28133c,28,48),(0x4c3a9be3a927baa6ac0c,29,29),(0x654ae2aabaa0398ca420,30,34),(0x5935657e9fead86637a0,30,45),(0x63042a64c84c76601c05c,31,34),(0x2cef8f52e3fa80972928,31,43),(0x7f52b8fc792fbdaf7998,32,36),(0xb1ca0368e814f8d50a6,32,39),(0x27af75de8225d8cd33ee0,33,36),(0x10f1058a5ea4088fcaf4,33,43),(0x6da535e944d84f950968,33,46),(0x54ac3f0240bb02c682c6,34,38),(0x1f41d0f3e389696f52a6,34,39),(0xcaab761986a190c882,34,40),(0x4cc7a07122a81f1ac8bc,34,41),(0x2e474b9cbbde0fc9cdb6,36,39),(0x57b95f6556345d1b774,38,43),(0x2abb753c2d20d22ba5a4,38,45),(0x1546a94735f41fcc4ba2,38,46),(0x13f2cf148e9d167a180,39,39),(0x307c3cb06c79d023512c,39,45),(0x2216f9f0b1f74f6d859b,39,48),(0x12caffe463da561e1f62,39,49),(0xda7ff74d1893078cb3,40,43),(0x1d55d949daca08e044ab,40,47),(0x8890aae3a80cb876e93,40,48),(0x26c925f39e176055c89f,41,45),(0x1929f51dcb3eb69857bd,41,46),(0xe70af67ac849d30ccd,43,43),(0x2a28917c9d335c7d65b7,43,47),(0x3f3893d0285d34ee3c6ac,48,48)]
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
theorem conclusion : AffineWireTree.Solves t53 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C01.N53

namespace W113Vega13.C01.N55
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t55.length := ⟨by decide +kernel⟩
def p : Fin 11 → CachedRows.Data := ![⟨2,0x56656f337b15b48be7c64,0x210010000111,[.raw 2 0x3df7fd5 19 0x13102032b022701261925141314120a117d0f]⟩,⟨2,0x202ea1551b72440104818,0x1101001010021,[.raw 2 0x177ddfd 25 0x13002322d022b022732246422051d051b0518051405123215]⟩,⟨2,0x1c09fb32b6744fce66f0c,0x10010101120,[.raw 2 0x3df775f 26 0x192d012b0127322219090a300a24011d011b0118011401120a0f]⟩,⟨2,0xd85f7ef5e98141b79e14,0x110020000111,[.raw 2 0x35fffd5 28 0x13102092b01290e27092601c8240a21281d5a193218018c1704bf15]⟩,⟨2,0x98564b9aa939cd1673b4,0x10010200111,[.raw 2 0x3df7fd5 21 0x12d022204032b022701261925141314120a117d0f]⟩,⟨2,0x900ae769051312f0506c,0x110101020011,[.raw 2 0x35ddff5 47 0x196311930192f322d7d2c072b022902de2446205a1d3c130a120a1003901b062b012602ac230a1a78183c0e02c50d]⟩,⟨2,0x13d5c384e7e9d52335218,0x111001020011,[.raw 2 0x357dff5 47 0x42b01c3230220011e511d011c021a01160113290e020d01cd171931192f012b012601962432230a191e180a116413]⟩,⟨2,0x3b2ac575a268cdbe4654,0x1101101010021,[.raw 2 0x175ddfd 26 0xa300a24011d011b0118011401120a0f192d012b012732221909]⟩,⟨2,0x7b13adb67f617f4510c,0x1000110121100,[.raw 2 0x1fd775f 47 0x1931192f012b012601962432230a191e180a116413042b01c3230220011e511d011c021a01160113290e020d01cd17]⟩,⟨2,0x140247ceb77229f7ec2e4,0x1101100111020,[.raw 2 0x175f57f 27 0x19313230032b0327322464220a1d0a180a140a130a124b17012d02]⟩,⟨2,0x9e2a5b3eb92e4a25f820,0x10110121100,[.raw 2 0x3dd775f 27 0x32314b2d032b02290128322432221e200a1c281814147d17013002]⟩]
def pts : List (ProductTerm t55.length) := [(0x3a0f95e0f2f17924cdc20,12,29),(0x6a328ce6581334891d04,13,46),(0x325458f4b1da68111610,14,43),(0x581cbbdec8ff2783e07e,15,29),(0x33524bb25c51bea322d6,15,43),(0x3de842dbe79e0af9f1a08,15,49),(0x9387b3eb04a9992355b2,16,29),(0x18796c1e88d6734013a68,16,47),(0x27abf12130700632715ac,16,49),(0x1416bc1fc8fc327c16948,17,19),(0x36288cce8b7242ab65a18,17,32),(0x1a04f018bb9785ef8788,17,38),(0x564637847f986be2f4c4,17,41),(0x68bf1b488588cd51998,18,19),(0xd99489484b55ed3531e8,18,20),(0x105d0efafe3b4ac1468b8,18,28),(0x9863ed3da73916391bc9,18,39),(0x2039ebb087bf3fd71a28,18,40),(0x8d73e217802b7351fdf0,18,41),(0x6a9573e6c757412a5336,18,43),(0x104fac18bc8885272ee08,19,19),(0x1dac6f828d31206bdd1c0,19,20),(0x15f3c3661cbe2bfb40af8,19,32),(0x7657b8b21a78e0780b39,20,39),(0xe26f2e1a58b9148acc9c,20,44),(0x5d39808a2b13723400ba,21,43),(0x13347e09a67a8b32ad0e0,22,22),(0x2ce0d88cf236366d0a98,22,25),(0x14908788b67222256aa84,22,44),(0xaddbe6923470ae54c8848,23,34),(0x1a0129b2cbec28be87780,24,24),(0x787bf2b466ac3c252c0,24,25),(0x2e9ca4ff87af93857660,24,32),(0x1bff353cae5fb8aeb458,24,38),(0x2b00675fa6f96db5ad51,24,39),(0x8362e937a8c805fe998,25,28),(0x12f1ae0f33070279a29a0,25,42),(0x1f6af97bccf1a960b1590,25,45),(0x691cd51bcac6ae437fe0,26,34),(0x1800fe90fa740ff169ce,26,43),(0x47594349e6d0aac3ec704,26,45),(0x85c595c2121ada9b9dd,27,39),(0x2fa2b5995e76d1e62f9a,27,43),(0xa91d41fc7c9e2125a0e54,27,45),(0x2c14fd933bdc1090daf4,28,39),(0x297ad5ca4b39f3647f14,28,40),(0x128bd9b01001c94f3460,28,43),(0x1ae970cd41bd612eb0678,29,29),(0x8ad2218cb885ab7f7660,29,33),(0x157c6a1956220f640d79,29,38),(0x35f27ca44da3b4d48034,29,41),(0x385d724147cbe062dddc0,29,47),(0xce31ad4b1d1a8dc9b0b08,30,34),(0x1646dae98df310cd4044,30,43),(0x3603f6db38c379c781170,30,45),(0xa3a65dededa5c333ba0e8,30,49),(0x8f49940d278740388fb0,32,39),(0x3090ea9dbf0cf953cb04,32,43),(0x16cf25b85aeddf41fdc50,33,36),(0x3bb206e20672df78423e,33,43),(0x97a945553f7e19dfa18,33,44),(0x4da730922b7fb6c649f4,33,48),(0x1da1c52f7df43f749fd88,34,40),(0x66928564e407f17b9600,36,38),(0x6ef094c446ec97318cfa,36,39),(0x1fcf23f372bb78715a12c,36,40),(0x1606dcff69541124abf,38,43),(0x7dca17fcf188470485b2,38,45),(0xf5a335aa298d1cfe45ba,38,46),(0x194db9ac0e1f2afb92020,39,45),(0x1a47c3f62a29bb21b9cc,39,46),(0x9460a2db846ee129437,40,43),(0x19e6b0136e536a41c478a,40,45),(0x10ac09b678d7c8f07270,40,49),(0x134d3800beca39d220e,41,43),(0xdde2e6624a9aef5fe770,41,45),(0x1075ad66f0a7120979174,41,46),(0xd6ef39b320321efb086e,41,49),(0x4c26c5580689b4227d5c2,47,47),(0x6835692a3e8fcb0a4d1a,49,49)]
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
theorem conclusion : AffineWireTree.Solves t55 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C01.N55

namespace W113Vega13.C01.N57
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t57.length := ⟨by decide +kernel⟩
def p : Fin 11 → CachedRows.Data := ![⟨2,0x45037c4cea22d02dc3c,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020b04013102]⟩,⟨2,0x83801895b7cec2b4672,0x10110101120,[.raw 2 0x3dd775f 27 0x643102ac2d102b0b2703902406a0220a1e501b321403a913013002]⟩,⟨2,0xb577c10b02558980982,0x10012000111,[.raw 2 0x3df7fd5 19 0x12d02032b0129022719250a13141214117d0f]⟩,⟨2,0x1397d17967093d6552a4,0x1101102111000,[.raw 2 0x175f57f 19 0x32b0129022719250a13141214117d0f012d02]⟩,⟨2,0x49862f064f47849a022,0x1000110121100,[.raw 2 0x1fd775f 51 0x532052f052d022b01dc24642304192e180411040f120e7d17042b01c3230220011e511d011c021a01160113290e020d01cd17]⟩,⟨2,0xb96cc3e921933dfb7f0,0x1101001010021,[.raw 2 0x177ddfd 27 0x13002643102ac2d102b0b2703902406a0220a1e501b321403a913]⟩,⟨2,0xf2d640ee2f54bf4f11e,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013102]⟩,⟨2,0x55791b8f3a03f86180,0x10010101120,[.raw 2 0x3df775f 26 0x192d012b0127322219090a300a24011d011b0118011401120a0f]⟩,⟨2,0x3400a663428cb249524,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13102012d020b04]⟩,⟨2,0x4ae329069431b395c46,0x111001020011,[.raw 2 0x357dff5 51 0x42b01c3230220011e511d011c021a01160113290e020d01cd170532052f052d022b01dc24642304192e180411040f120e7d17]⟩,⟨2,0x391af0bee4d4d42f63e,0x10110121100,[.raw 2 0x3dd775f 21 0x322d012b012832220a200a1d14180a103211013002]⟩]
def pts : List (ProductTerm t57.length) := [(0x1822382c33e771e2eca0,11,32),(0x82fc6cd28edbfd2eb04,12,17),(0x2fa2f670c3017896516,12,43),(0xaccacaa3da097151b766,12,46),(0x5d8fc0e0aa0842c74f6,13,45),(0x846e4d745a44d203a90,14,29),(0x895cb6d3f4ac44d8f80,14,34),(0x13c55e4bad9d153ab64,14,43),(0xd4146de115f3fba248,15,17),(0x69ad32287253e6fb90,15,43),(0x78309aa4277b12ab7ce,16,50),(0x6f536040803e8905108,17,32),(0x1c1c7876340c606d250,17,37),(0x77efc04f63af6915394,18,29),(0x1b73cde12bc99c6a8cac,18,34),(0x3075c94127b5bb2ec4b4,18,36),(0x34aa1373e3f05f64fa34,18,37),(0xfaa95e8e287a2a5b32,18,40),(0x3bdd74eaf5c0b313a0a,18,43),(0x24960e0336d5efc517a6,18,44),(0x1854292d90d84d11e378,20,34),(0xab6280ca3799008b0e,21,43),(0x7853efc9204afbb9c9e,21,46),(0x650659df3dd9752ee24,22,34),(0x374438e544605ee6f9b4,23,34),(0xb2b8f1e426b287ecd4,23,43),(0x95c453007f32879ec14,24,24),(0xbb3b41531669c984100,24,32),(0x1154ea6a7f4296b34224,24,34),(0xb4d3767b878fda526f4,24,35),(0x140d0e127c030c24794,24,39),(0x263a93faa1236f1e0b40,24,45),(0xfc1bce49f2d215e6734,25,45),(0x4a9a4bfec34d6e1e12f8,26,34),(0xa91b5241ac0dc874970,27,35),(0x904584779670cdebf2a2,27,45),(0x2a20827dd07450c057a8,28,36),(0x177e9ad5065b2ae4e76,28,39),(0x86ce6e5f67da9c01188,29,29),(0xc77b300cf64f1643c34,29,32),(0x25973bb27d4dd73b22,29,40),(0x1170ecb04dc0e148513e,29,50),(0x19dea9f3efacf5e3e3b0,31,34),(0x3b4a3fcd4a4e865232c4,31,36),(0x3a83241debe054d54358,32,36),(0x4b432879612fcd2fec,32,38),(0x23e29692f3ad58401f4,32,39),(0xa02142aae951e532e4,32,40),(0x1c929098047f186e60a4,32,48),(0x83fca498147b05dd45f8,33,34),(0x1e4ff74015880c51280,33,43),(0x5c568b35bfc363b3042,34,39),(0xe49f1b72e7dcf01136a,34,40),(0x2bb962587f02a12b4806,35,46),(0xc4ca257bb6e00c59c8,36,39),(0x195a2c5542c6ef7128a,36,40),(0xe0da2fd9e424a3504d50,36,50),(0x4bc39b318dbd93e1a1,38,43),(0x6483c564a83daec834c,38,45),(0x4d46d84d26a02a93445,38,46),(0xc866e469fb8d9feba,39,39),(0x6899dd245f6af50a14,39,45),(0x2ae875e06f5e87942a,39,46),(0x406e5ec1137f8e6cb16,39,47),(0x2c3911c53b661a8629d,39,49),(0x3eb4db0a343d86a3ee,40,43),(0x36474ab27235bd3315a,40,45),(0x28c76b9b93c5c31f9eb,40,49),(0x389d52e796a5d2c6a15,41,45),(0x4302b5cb74dd5a60a81,41,46),(0x7b35fe12c8b827f3637,43,45),(0x2936050a46d258689cc,43,46),(0x1e76480fb2e168c5178,43,47),(0x3846f2dc0e3322ff251,43,48),(0x374739ee60ae6b6d1656,44,46),(0x3e3f297c26ccc9388369,45,50),(0x70d95d1de4a30c51eec,46,46),(0x3a12f8351fa8f215380,46,48),(0x3a937168d1d358cbd7d9,48,48),(0x270d0e590496cf8b3e8f,48,50),(0x49288035882931826e05,50,50)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 2
def width : ℕ := 101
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
theorem conclusion : AffineWireTree.Solves t57 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C01.N57

namespace W113Vega13.C01.N58
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t58.length := ⟨by decide +kernel⟩
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1a6bff0fb741b59bce3e,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13102012d020b04]⟩,⟨2,0x2c5584ce3611580a07e8,0x1101102111000,[.raw 2 0x175f57f 19 0x32b0129022719250a13141214117d0f012d02]⟩,⟨2,0xe85a5e84528bdd5e4ca,0x1000110121100,[.raw 2 0x1fd775f 50 0x52f052d012b6e243223021918180211020f080e0a0b4117042b01c3230220011e511d011c021a01160113290e020d01cd17]⟩,⟨2,0x2a9bde449de75fd945b8,0x1101001010021,[.raw 2 0x177ddfd 29 0x13002643201c82d0c2b072701c82404d822281f0a1e281b321402c515]⟩,⟨2,0x63ecfa6df612bd4293a,0x10011000121,[.raw 2 0x3df5fdd 25 0x12d023230022b022732246422051d051b0518051405123215]⟩,⟨2,0x29a48b210b685b98483a,0x10012000111,[.raw 2 0x3df7fd5 19 0x12d02032b0129022719250a13141214117d0f]⟩,⟨2,0x17a45a8bcef9199505be,0x10010201110,[.raw 2 0x3df7f57 17 0x192d012b0127322219090132020b020006]⟩,⟨2,0x89a3b5519ff4e0d9dc4,0x110010201110,[.raw 2 0x35f7f57 17 0x192d012b01273222320b190b0132020004]⟩,⟨2,0xa3b942d994728926980,0x10012001111,[.raw 2 0x3df7f55 23 0x2ac2d092b0427321f28160a15281202c50f0132020b04]⟩,⟨2,0x452d9ccbaaea3bc2bc2,0x2010010001111,[.raw 2 0x3df7f55 8 0x12f020132020b04]⟩,⟨2,0x356280a4080f8679ab8,0x2110010001111,[.raw 2 0x35f7f55 8 0x12f020b04013202]⟩,⟨2,0x7f744ed6f0c799c4fc,0x10010101120,[.raw 2 0x3df775f 26 0x192d012b0127322219090a300a24011d011b0118011401120a0f]⟩,⟨2,0xb4252c14fe9201cdd3c,0x10110121100,[.raw 2 0x3dd775f 21 0x322d012b012832220a200a1d14180a103211013002]⟩]
def pts : List (ProductTerm t58.length) := [(0x1022438f2e696b6ecf3c,11,15),(0x556e4b11a0a1de42c598,11,31),(0x48b8e06a1397eb9c774,11,33),(0x44f41ffce840d803802,11,38),(0xad650e1655c5c94049a,13,45),(0x33d0865f599297573042,13,46),(0x36e556636ec5653edb8,14,15),(0x13bae6bba925e088efbc,14,32),(0xd175363c84f37f952c0,14,43),(0x75e7fa9238faaefb654,15,24),(0x222f85b1817d9c74bac,16,17),(0xc44c25e736e4b759f60,16,24),(0xf61cce53bcb6323496,16,43),(0x20e84daefc49c521e164,16,47),(0x905033f9735f2a18910,17,36),(0x3d25f87317a3e01de042,17,50),(0xbbc417c69990ce5d64,18,39),(0x73cf7cfa48816a0361c,18,40),(0x167a153e9eba4030bce,18,43),(0x90d71177a3e055658af4,18,50),(0x5b7646d5d27ccfa643e0,20,34),(0x106305ee715757e2cc0,21,43),(0x4dd181dc481615a7f6c0,21,46),(0x48e5dd86e1b5b4ec7b18,21,50),(0xdcd617d06c7aadab6a0,22,44),(0xc7ba6a6fe68cab9c7ea,22,46),(0x5c051980f28dc7e9d462,22,47),(0x7dab0f6be40ea474f622,22,50),(0x84472703ddbfc5bb390c,23,34),(0x4755c5c4d98cf81a21c,23,43),(0x9e8b03886327cbd4830,24,24),(0x1aa34dc24d50092304,24,30),(0x13e499818ae76025dc90,24,35),(0x9d30fa6e35325a82c,24,38),(0x82e1139f0fd769ee458c,24,45),(0x29e8f9e3ac2e949ae20,25,43),(0x12f7e3f2c7060d9554dc,25,48),(0xcba23b588efe4c5ca388,26,34),(0x9f1191ac14db934ff98,27,30),(0x11e82ef94e8b080d137c,27,32),(0x107aa653cf84c01f2a5e,27,37),(0x22967cea1780e68ad92,27,38),(0x189bd7fe7905d1c973b1e,27,45),(0x6932078f7da0e45bf790,28,36),(0x38e413cbf48ebea4c16,28,39),(0x1203b79bb30e99c7c86,28,40),(0x7e048d6b435ded1a428,29,29),(0xb4252c14fe9201cdd3c,29,32),(0x1d2c058adc378f874f20,29,35),(0x410f90fbb23a26d3c724,29,48),(0xa46e8ccc00d09ef67bc0,31,36),(0xb796c556ff987ccb6e,31,40),(0x485d288be41cfe45e238,32,36),(0x5dff285711f34ed54a,32,38),(0x541a2619646085f6494,32,39),(0x8af7b13c84f424e2190,32,43),(0x1581f9e2bf7055a5b03f8,33,34),(0x7072704db2fb97714da,33,43),(0x158cb1726e9cb6cbf926,34,38),(0x175008ea86335677b6bc,34,39),(0x1c5d8bc1972d72877d20,34,40),(0x897c95ba40897696f3,38,43),(0xb3b68cc3d79700b3c6b,38,45),(0xcd730cf9193bf7f1291,38,46),(0x4e20cbd9a6b15132d8,39,39),(0x115ab6e089188e5973,39,40),(0x305a94f646bd225a84,39,43),(0xd41c4511a000e07fb7,39,46),(0xc4dac0ee81e590e3ab1,39,47),(0x80c53c62f3d123b0be9,39,50),(0x9eb108f3a7f9ce6123,40,43),(0x6bbd9fd284cbee10b3c,40,45),(0x1c6452b00816d4a0ad9,40,47),(0x71889959304f35b31b3,41,45),(0x27c24e46b39810382b3,41,46),(0x125b0d6685e316156917,43,47),(0x104553a32577ae228d04,43,50),(0x702c4ca892291d499296,50,50)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 2
def width : ℕ := 101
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
theorem conclusion : AffineWireTree.Solves t58 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C01.N58

namespace W113Vega13.C01.N59
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t59.length := ⟨by decide +kernel⟩
def p : Fin 16 → CachedRows.Data := ![⟨2,0xb24bb1ec86f76c1f4,0x1101101210001,[.raw 2 0x175ddfd 17 0x12f020c020006192d012b012732221909]⟩,⟨2,0x2f0e4ed2690f359b9e,0x102101111000,[.raw 2 0x37dd57f 23 0x3c22f0c2b07273c1f0a1c0a1a32163c1203db11012e02]⟩,⟨2,0x8a760cf60e2d0192,0x101102110000,[.raw 2 0x375f5ff 24 0x12f0202ac2d092b0427321f28160a152812058a0c02c511]⟩,⟨2,0x9328629bf3fc18ef2,0x1101102111000,[.raw 2 0x175f57f 19 0x32b0129022719250a13141214117d0f012d02]⟩,⟨2,0x13d36b9fa4d56755cc,0x101101120000,[.raw 2 0x375d7ff 23 0x12f02142e0f2d012b02210219021304120410040f1413]⟩,⟨2,0x1d26ddbce216b366,0x1101102110000,[.raw 2 0x175f5ff 23 0x12f020c0402ac2d092b0427321f28160a15281202c50f]⟩,⟨2,0x24f94fbfe7ab892ae,0x1010012001111,[.raw 2 0x1df7f55 24 0x2ac2d092b0427321f28160a152812058a0c02c511012f02]⟩,⟨2,0x2828583bdf1098926,0x10012001111,[.raw 2 0x3df7f55 23 0x2ac2d092b0427321f28160a15281202c50f012f020c04]⟩,⟨2,0x3291246c2dd40a7b6,0x1012010000111,[.raw 2 0x1df7fd5 23 0x12e0203c22f0c2b07273c1f0a1c0a1a32163c1203db11]⟩,⟨2,0xb9e997cf8fd6ff5de,0x10012000111,[.raw 2 0x3df7fd5 19 0x12d02032b0129022719250a13141214117d0f]⟩,⟨2,0x47f73cc8bd4ae686,0x1010210001110,[.raw 2 0x1df7f57 15 0x192e012b012732241909012f020004]⟩,⟨2,0x6cd68eaefba38cbd4,0x10010201111,[.raw 2 0x3df7f55 26 0x2ac2d082b032704d822281f0a1e3216281202c511012f020c04]⟩,⟨2,0x1b54774816bc39e70,0x1010010021111,[.raw 2 0x1df7f55 23 0x142e0f2d012b02210219021304120410040f1413012f02]⟩,⟨2,0xea7bcb23ebae24a00,0x10010201110,[.raw 2 0x3df7f57 17 0x192d012b012732221909012f020c020006]⟩,⟨2,0xa5c66f0118f7a8aba,0x1000110121100,[.raw 2 0x1fd775f 55 0xa2d032b02ac24018c23021a02193e18021202110210040f1c0e01a519042b01c3230220011e511d011c021a01160113290e020d01cd17]⟩,⟨2,0x9abf3f6ce88f9d02,0x111001020011,[.raw 2 0x357dff5 55 0x42b01c3230220011e511d011c021a01160113290e020d01cd170a2d032b02ac24018c23021a02193e18021202110210040f1c0e01a519]⟩]
def pts : List (ProductTerm t59.length) := [(0x361b064bea9e25c994,11,31),(0x1e3b02eeacd4e762bc,12,19),(0x266095c94a91d09f64,13,36),(0x152d03391b031374e,13,43),(0x34be9819e70119b1d4,14,14),(0x11dc3d4491a9163528,14,16),(0x2a8d26443da8111f4,14,19),(0x1c1ff3b90ac1cf4ae0,14,24),(0x2d31095da173b7550,14,25),(0x16b34efbb877e5ae04,14,27),(0xb577d4694f996830e,14,43),(0x84ef38ff808f7fc94,15,31),(0x15d3600f9dcf51f19c,16,31),(0x108b0c22806eb9b78,16,43),(0x42ac72074b9715db0,18,39),(0x30d4bfd2253e3949a,18,40),(0x1530077d384e61e07fc,20,34),(0x3014ccc84e12495e14,20,35),(0x59a76467ecd0032f2,20,43),(0x8553e799ee8ab33854,20,45),(0x99b30686094d45a8,21,34),(0x4cd9834304a6a2d4,21,45),(0x147842b8626a040d2ca,21,46),(0x26843e3322ffa00e36,21,47),(0x2fb12860b69fd6c044,22,34),(0x90cb996dfa9b3effe,22,43),(0x2d536c9ee088e27e4,23,35),(0x3f3da3d3a7814d7d72,23,47),(0x10bf33ed6e800d5d10,24,24),(0x758aa02bef100eaeb8,24,35),(0x52dd7b34153cf713a0,25,46),(0xda02b9a77dc9dc7b4,25,47),(0x121bd33a5927feb1944,26,36),(0x376723e83def45bb4,26,43),(0x1934bd7a130606dd3c,26,47),(0x21268ad3c9f613da6,27,43),(0x61c7c6171a3bd95204,27,45),(0xc114cb9bd8c4b9408,28,34),(0x52f18718e7006f268,29,29),(0x1f010701e6d9f8b0a4,29,35),(0x21bb5ed9daa1e76bc,29,43),(0x1404391d27a3f9888,30,43),(0x44eb49a8eab4bc36a,30,45),(0x66b2faa1d891236408,31,36),(0x169bf50223d5932ea,31,40),(0x2fee75760946e334c,32,39),(0x16239c223758e9f930,32,45),(0x7a3b1740ede9f3a0b8,32,46),(0x2035eb8ab125885e58,33,34),(0xcf0bdcf333eefab2e8,33,36),(0x47bd429969ea8f842,33,43),(0x79124985e203b0bd06,33,47),(0x4833fc491d966c852,34,38),(0x2c21704737086fbb4,34,40),(0x8a83fea6b83edc2f8,34,41),(0x185df22326aca75f18,36,38),(0x25009fc3cf665a66b2,36,39),(0x1dd6e56bf67451300,36,40),(0x6562602e4d23d5612,36,41),(0xd0bd8924214402a5,38,43),(0x2065f9d93631676e5,38,45),(0x2fd310ce998a3c0b8,38,47),(0xa213a7a5ff6d9e14,39,39),(0x86ea4bd1cb38f154,39,43),(0x13440a036ed3a552c,39,44),(0x1f5971bbb89794b303,39,46),(0x170f5427928d93e8c1,39,47),(0x3bf2581acc0f5cf5,41,43),(0x64fa280b8f47159f0,41,45),(0x322f48124e92a8dc1,41,46),(0x18706bee3c5742024,41,47)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t59 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C01.N59

namespace W113Vega13.C01.N63
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t63
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t63.length := ⟨by decide +kernel⟩
def p : Fin 15 → CachedRows.Data := ![⟨2,0x11362fde1e15385f9dd8,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13102012e020904]⟩,⟨2,0x2393ad9021b57087744,0x1100102111000,[.raw 2 0x17df57f 8 0x12e020c04012a02]⟩,⟨2,0x3e09ae9e09734e0c486,0x1011010002111,[.raw 2 0x1d77fd5 8 0x130020904012e02]⟩,⟨2,0x1749cbe32e18d227e8c6,0x110101020011,[.raw 2 0x35ddff5 38 0x19311930192e192d012b012932240a201e1d0a136415062b012602ac230a1a78183c0e02c50d]⟩,⟨2,0x13cc9df3a07cb246d318,0x100101211000,[.raw 2 0x37ddd7f 17 0x12e0205310a22021d0218021604150f0d]⟩,⟨2,0xd41aee28639e60ca630,0x100102111000,[.raw 2 0x37df57f 21 0x12e020530052d052c021d021802150211020e0f11]⟩,⟨2,0x4cf9851bde752278f02,0x100101112000,[.raw 2 0x37dd5ff 8 0x12e020130020904]⟩,⟨2,0xb650af1d1eb6a526a04,0x1010010002111,[.raw 2 0x1df7fd5 8 0x13002012e020904]⟩,⟨2,0x83f59c36ab706fe345e,0x11012000111,[.raw 2 0x3d77fd5 8 0x12a02012e020c04]⟩,⟨2,0x1cd4b50470114326ecfa,0x1101102111000,[.raw 2 0x175f57f 19 0x32b022701261925141314120a117d0f012d02]⟩,⟨2,0x2f0787ec262ffd09fb2,0x111001020011,[.raw 2 0x357dff5 42 0x42b01c3230220011e511d011c021a01160113290e020d01cd1705310530052e0a240220021906180f0f]⟩,⟨2,0x4d749fb3697f202e914,0x100102111100,[.raw 2 0x37df55f 8 0x12e020204012c02]⟩,⟨2,0x8db51f1c488dc23672e,0x1001010121100,[.raw 2 0x1f7775f 38 0x62b012602ac230a1a78183c0e02c50d19311930192e192d012b012932240a201e1d0a136415]⟩,⟨2,0xf921f986846322f2b8e,0x1000110121100,[.raw 2 0x1fd775f 42 0x5310530052e0a240220021906180f0f042b01c3230220011e511d011c021a01160113290e020d01cd17]⟩,⟨2,0x2298c03d14e203ab81c,0x1110020000111,[.raw 2 0x15fffd5 30 0x1310203a92e01fa2c062b01962a012801fa223c1b0a196e180a1402ac15]⟩]
def pts : List (ProductTerm t63.length) := [(0x11661cca4cccbeaea6bb4,12,19),(0x2b000a98031151218148,14,24),(0x7113a9ad0e9153a42,14,43),(0x19ef4445e9dbb00ce0d,15,43),(0x36038abbac66a04f22a,16,43),(0x4faa803ebb301c6a070,17,24),(0x28a74dc8141f3034cd8,17,39),(0x4c8066d71e3c265687f0,17,46),(0xb0a9bf4af71639ab9a4,18,24),(0x19d179fa04bfd064c6f4,18,34),(0x642725dc88a1a7a604,18,39),(0x642725dc88a1a7a604,18,40),(0x19b6f58d45751cc0842,18,41),(0x5d2c8941011773a86e0,18,43),(0x34f791da5d3ebcb72a6e,18,44),(0x53e96a126e80488548,19,19),(0x53e96a126e80488548,19,32),(0x4ff019f84e5148f57280,19,34),(0x24b3a7d1ac5e2f782cd,19,43),(0xfe7786afa1a0edf8b45c,20,34),(0x5970e2cf92775158fe8,20,35),(0xec3bd2cc55a5bb1f2b0,20,45),(0x3726885f3c38dbf68214,21,34),(0x1e180bec552501e521,21,43),(0x1669a90aaeb09564cd8c,22,29),(0xeeaf992f682dbcd5ca0,22,34),(0xf2059abb06c2e3104,22,44),(0x747864b99e61aa32b56c,23,34),(0x2acec4c93a4046cb4650,24,24),(0x124e33a33b0c22ed5a6c,24,35),(0x6eaeeb2d7bccebc230,24,38),(0x9e6a1247b960ad2e66fa,24,45),(0x17be1ccc00a285effdda,24,46),(0xd1c7892e1440b54d34,25,44),(0x194fbc7a6bc41bd5aada,25,45),(0xb2b8f56df6f739e6086,25,49),(0x47471c74aa1ad3e77428,26,36),(0x1f303e84a904cc6d4d1,26,43),(0x135bc88b3b78f535e582,26,49),(0x31aab3b7206306c0fd48,27,37),(0x1410d0f1dc885fe56720,27,45),(0x3afdfaebc4cfd6a26270,27,46),(0x79e8e53e84ed7986fc00,28,34),(0x8d8bb82eb0e47eab1f44,28,36),(0x29dd072507bc6a9b12f,28,43),(0x3ae28227096e7c713e86,28,46),(0x35d9e8752710f84cd4f0,29,29),(0x4a6be99d944817e1b28,29,32),(0x459137538313d7e63ab4,29,35),(0x2387921665f3c5e327e,29,39),(0x9a595c8e033d78b5b0ca,29,45),(0x24e50037c1d16ed53034,29,46),(0x808f13de030edf6cb978,30,36),(0x19c6e0c1703d0da075b,30,43),(0x12dd71d8123dd0febf8,31,43),(0x778d917bf30880377b6e,31,49),(0x51ff05fc7dae266473c8,32,36),(0x642725dc88a1a7a604,32,39),(0x10d933eadc5b22981a18,33,34),(0x1879100a8725b9c636c,33,39),(0xd62aa5109f3a1ebc80,33,43),(0x5fb265ce6931a968e90,36,39),(0x29225ac435e1020e0be,37,47),(0x1c2fb9a8cffba2a38b5,38,45),(0x41acb52025696475835,39,45),(0x18fb9ba31e3a4c4eb5e,39,46),(0xc55f83f9ded9af1c6f,39,47),(0x1bd9ad01a8a84e16c31,39,48),(0x13beb629cc30c26b5d,40,43),(0x278634be35b2e85039f,41,45),(0x4e6d5b5b72f00712d90,41,48),(0x553b213e159b443eb86,43,49),(0x3a76a9ed3738af5f2078,44,44),(0x37ec727ceefb42bd58e,44,47),(0x5b155b592e96e7922a2b,45,45),(0x1933928edaa6fd8e2942,48,49),(0x3a19dcc060ab917c92d5,49,49)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 2
def width : ℕ := 101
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
theorem conclusion : AffineWireTree.Solves t63 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C01.N63

namespace W113Vega13.C01.N64
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t64.length := ⟨by decide +kernel⟩
def p : Fin 12 → CachedRows.Data := ![⟨2,0x583d9924ec4544ae14,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d020b040131020c04]⟩,⟨2,0x12822f8c8a84c53e8d0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12c02012e020204]⟩,⟨2,0x2036222c5a95024ba0,0x101102111000,[.raw 2 0x375f57f 10 0x12e020904012d020c04]⟩,⟨2,0x13ccfae644c69d9431c,0x1101102111000,[.raw 2 0x175f57f 19 0x32b022701261925141314120a117d0f012d02]⟩,⟨2,0x2e51d82a6ebf129c00,0x100102111100,[.raw 2 0x37df55f 8 0x12e020204012c02]⟩,⟨2,0xad1a0e65ef71ceed74,0x100101211000,[.raw 2 0x37ddd7f 17 0x12e0205301422021d02180415020e0f0d]⟩,⟨2,0x1b73271a507c1a5c8f8,0x1000110121100,[.raw 2 0x1fd775f 53 0x530052e052d022b01dc246423021a02192e180211040f140e7d19042b01c3230220011e511d011c021a01160113290e020d01cd17]⟩,⟨2,0x4f7d3009139625d898,0x1102111000,[.raw 2 0x3f5f57f 23 0x131020530052e052d012b642432230213020f220e3c13]⟩,⟨2,0x9e82e5a63fbcb290f4,0x1010010002111,[.raw 2 0x1df7fd5 8 0x13002012e020904]⟩,⟨2,0xcbbf11b15c59f85e4,0x110101020011,[.raw 2 0x35ddff5 41 0x530052f052d022b01dc24642304202e1d0413120e040d7d17062b012602ac230a1a78183c0e02c50d]⟩,⟨2,0x11a248a7d6d2e9fde1c,0x110010002111,[.raw 2 0x35f7fd5 8 0x12f020131020c04]⟩,⟨2,0x54fd66d5a25cd8f558,0x111001020011,[.raw 2 0x357dff5 53 0x42b01c3230220011e511d011c021a01160113290e020d01cd170530052e052d022b01dc246423021a02192e180211040f140e7d19]⟩]
def pts : List (ProductTerm t64.length) := [(0xd2c399eb81db289910,2,39),(0x10dbf4f0688d957b043c,11,48),(0x44bde488da8698e3f8,12,18),(0x21852e9c3054316f398,12,25),(0x10f18cfc31117e2368,12,39),(0xfe8343accc6ae1192,13,43),(0x4a7e60860437d2af858,13,48),(0x221b44a0aae0ced73a8,14,19),(0xf341559503d93b8bc8,14,24),(0x8884ee2003f6d66a0,14,43),(0xa5616907806a4fa170,15,49),(0x1d4669bf98f5200352,16,43),(0x2f8d7b50f6f2af9f4a8,16,45),(0x11939cdd83f509f6530,16,47),(0x37ca28a10edee002c8,16,48),(0x878f725e507754c590,17,17),(0x3923d65d0c3e5f2938,17,19),(0xbecbb4b5b22e8fe258,17,29),(0x5421f1e5ad4c6c0cdd8,17,36),(0x2da8fffeb9a001cc44,17,39),(0x104adf16a80fdf3bea,17,43),(0x409fdc1f9f8a910a0,18,41),(0x35d055cb65feaf0316,18,43),(0x144452b465dca807b94,18,46),(0xa490a9dde680db44c0,19,29),(0x5a3ce421fadcfa2e4e0,19,34),(0xb6882a0916396ec94,19,43),(0x91448c18bb06ddeca08,20,34),(0xc1f047053acbdd756,20,43),(0x65687ebdce173d80d4,20,46),(0x1b488170221edac1fe,21,43),(0x3b16955296260d4ea90,22,34),(0x2b59f4db05124be7c40,22,36),(0x3f413859aa2f6b6c6,22,43),(0x6cc3a1e588987e97fc0,23,34),(0x20303415aab16ee4d68,24,24),(0x4ecd6319405d6c60e8,24,25),(0x52ce83c7ed87e7761a0,24,35),(0x206705f133f88a7b4,24,40),(0x6c8584290f30608a220,24,45),(0xcda4e6b045ba6beb94,24,46),(0x10f0af2eb5db033340,24,47),(0x792718b1e440f44d9c,24,48),(0x1eb05fce8895e66e92c,25,44),(0x92607e763fb53691b0,25,48),(0x3a70d2eb2d95d250718,26,36),(0x3d93e989546e0549c,26,43),(0x2a5c696afd546f1740,27,36),(0x3fb3beffe10a59c2640,27,45),(0x2c72a7a6f76c3dad7d0,27,48),(0x184358809a119eb0620,28,34),(0xba30761616968a09e8,28,36),(0x17603443c2db51c6938,29,29),(0x6a03aa7b669ec570e0,29,32),(0x42bfe4e04e99e35a80,29,35),(0x1185079dde60f5d758,29,39),(0x6160ff49aa2fa10a178,29,45),(0x52d4db70eafa5c1b818,29,46),(0x8ea113893b0d24f5058,31,36),(0x715c66820f338b7cb8,32,36),(0x1c38396ed450687a970,32,45),(0x15e98ce7a5018dc12e4,32,46),(0xd31bb06312d5b7727e8,33,34),(0x2727a002ff24e279b8,33,43),(0x24a90cda4c15520d6c,34,39),(0xa411daccb78527447c,34,41),(0x159187c5e94e22d9654,37,49),(0x2cab6bebcb3f83de4a,38,46),(0x1b155066b13cb02348,38,49),(0x9d5cdabccec193c7,39,43),(0xefa6df67f6c12fbfc,39,45),(0x22d13d4ccaad0c19d0,40,44),(0x1e0a418099f1478446,40,46),(0x12dc306e5481a327ef,43,48),(0x53775b44c06d27fdd26,44,44),(0x4c8c241fa06570c35e0,45,45),(0xe80434d0d0e1ee68d6,47,48)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 1
def width : ℕ := 96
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
theorem conclusion : AffineWireTree.Solves t64 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C01.N64

namespace W113Vega13.C01.N65
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t65.length := ⟨by decide +kernel⟩
def p : Fin 17 → CachedRows.Data := ![⟨2,0x3d356fc78fe31f98328,0x1101102111000,[.raw 2 0x175f57f 19 0x32b0129022719250a13141214117d0f012d02]⟩,⟨2,0x6a580870e6c4e417a4,0x100102111100,[.raw 2 0x37df55f 8 0x12e020204012c02]⟩,⟨2,0xd7bf8b5df72dac1bc4,0x1100102111000,[.raw 2 0x17df57f 8 0x12e020c04012a02]⟩,⟨2,0x290291cc9142631ae94,0x100102111000,[.raw 2 0x37df57f 21 0x12e020a2d052c021d021802160211020e0a0c0f11]⟩,⟨2,0x1215d0bbd6a387eb504,0x111021000011,[.raw 2 0x357dff5 31 0x130012f012c06052f052d012b6e243223021918180211020f080e0a0c4117]⟩,⟨2,0xa8dacaa32b18ecf1a0,0x100101211000,[.raw 2 0x37ddd7f 21 0x12e02052d1422021d021802160215020e0a0c0f11]⟩,⟨2,0xb64726c7dcbf725bcc,0x11012000111,[.raw 2 0x3d77fd5 8 0x12a02012e020c04]⟩,⟨2,0xde8476502c4c037bac,0x101101210001,[.raw 2 0x375ddfd 17 0x130020004192d012b01273222320c190b]⟩,⟨2,0x395dbb578831f8d604,0x1010010201110,[.raw 2 0x1df7f57 17 0x192d012b01273222320c190b0130020004]⟩,⟨2,0xb2e37148797c583658,0x10010201110,[.raw 2 0x3df7f57 17 0x192d012b0127322219090130020c020006]⟩,⟨2,0x23b584b9c5a076c7fbc,0x110101020011,[.raw 2 0x35ddff5 32 0x12b78243c230221181d0a0e020d410f062b012602ac230a1a78183c0e02c50d]⟩,⟨2,0x112885b52ac1e199d6c,0x111001020011,[.raw 2 0x357dff5 50 0x42b01c3230220011e511d011c021a01160113290e020d01cd17052f052d012b6e243223021918180211020f080e0a0c4117]⟩,⟨2,0x23410411be1d4883340,0x1010010201111,[.raw 2 0x1df7f55 27 0xf2f232d012b5a243c232016041304120410040f3c0c5f17013002]⟩,⟨2,0x2ccb3e75d551827fbc,0x1011010200111,[.raw 2 0x1d77fd5 21 0x52d1422021d021802160215020e0a0c0f11012e02]⟩,⟨2,0x2dc350052875b3e251c,0x1000120111100,[.raw 2 0x1fdf55f 31 0x52f052d012b6e243223021918180211020f080e0a0c41170130012f012c06]⟩,⟨2,0x11aaeebc95386587024,0x11010200111,[.raw 2 0x3d77fd5 10 0x12a022204012e020c04]⟩,⟨2,0x401e04bcf57af803d8,0x100120111100,[.raw 2 0x37df55f 27 0x3c303c2f052e1e2d012b6e243223021a2218020f6e0b5a17012c02]⟩]
def pts : List (ProductTerm t65.length) := [(0x2238219f8e4c9abb90,0,40),(0xec437db3b28d1852c38,12,18),(0x171c1d680ee4502fcd48,12,19),(0x24b21fe6af635ce9c568,12,22),(0x10bbf64a889b2a8c0f9,12,43),(0x41989628511909797a,13,43),(0x40d82ecbc39bc796840,14,14),(0x4aaf74573bbf4fda88,14,18),(0x8d4080feaf985837e18,14,36),(0x1d22274f383d076e46,14,43),(0x6e48bf1b5fce352b44,14,44),(0x4f1a7588d4554f01fa0,14,47),(0x17db74d6727e0f9a1da0,15,36),(0x93e7272f1be0947395,15,43),(0x390bfd29d20e9cbbba0,16,29),(0x69448cd9540064c7db8,16,36),(0x64f06d465aeb71af30,16,43),(0x142b7714de20ae3e58,17,17),(0xeb0d05104a24823d00,17,24),(0xa64713b776513d6460,17,36),(0x2bdc5258244e04827c,17,39),(0x607f1b3bbac6388d78,17,43),(0xb572dc8a90d488dbd8,18,24),(0x4e9b91eab5547425f0,18,40),(0xf1a20c0b836f448f9c,18,43),(0x1267b2c9cef1e9e25978,18,48),(0x161150b780a79aecf08,19,29),(0x1fc357051aab69b1d00,19,34),(0x143f29ab50477d1f73,19,43),(0xf3d07892d3397a6e58,20,32),(0x10ac280cd6951e222218,20,34),(0x6ee8552fcbc7375cfc,20,48),(0x1c1cb3fe2083952f278,21,34),(0xcef0505cbd963c238,22,29),(0x1abe5184d359c04b50e0,22,34),(0xa3440629ca76b14ec,22,41),(0xc07c19c25d05296273,22,43),(0x4cabec4a83e87b3b7c4,22,44),(0x49d18f1c97090afbb28,22,45),(0x1a906ca2fd105239fc0,22,48),(0xafc2110a6a800c508f0,23,34),(0x2abb6424650d45934d8,24,24),(0x161150b780a79aecf08,24,25),(0xfdba03e4154169036a0,24,45),(0x812526e20e476833078,24,48),(0x10c6058784050d254e88,26,36),(0x4e654555f3fd68ea9b8,28,34),(0x10f95115e8e6ad47ebc0,28,36),(0x28ef6001fb0fd043670,29,29),(0x500d3c84e676567fd10,29,34),(0x89e83b600f5b08a7b68,29,35),(0x158e19c13799f5e0e8,29,39),(0x9b0345b9e6dc18f252,29,43),(0x12714100360d4ef6d14,29,44),(0x20d7f82cc07186f99248,29,45),(0xdcb33029c759790e40,29,47),(0x205fc5e4c1bbbc69668,31,47),(0x8123aada9ee1addda60,32,36),(0x3d11f2fbefde06da04,32,39),(0x806a5f97ffb54ad8e,32,43),(0xae942394095ab2921d8,33,34),(0x8e2e348de11d30adbd0,33,36),(0x416057da22483d1cc7,34,43),(0x12577c63e88c21a39f0,36,39),(0x2f6413cb1ceb89b302,38,45),(0xa15a65058a639f04,39,39),(0x582cbadaf3993a1040,40,45),(0x6242766562a9912f6c,40,47),(0x2410f968d949b71e7,43,43),(0x4b33cc140d850e221dc,44,44),(0x7d2bdf7280c38b7a92a,45,45),(0xbaf70f70ed9ab7ac54a,46,47),(0x688e3e77bf440205f48,47,47)]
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
theorem conclusion : AffineWireTree.Solves t65 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C01.N65

namespace W113Vega13.C01.N66
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t66
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t66.length := ⟨by decide +kernel⟩
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1d29b8abdddf7b594,0x1101102111000,[.raw 2 0x175f57f 19 0x32b0129022719250a13141214117d0f012d02]⟩,⟨2,0x61dca83552451f96,0x1001102111000,[.raw 2 0x1f5f57f 25 0x3c22f0c2b07270a21321f0a173c163c1203db11012d020b04]⟩,⟨2,0xcadd2ccb794f726a,0x101102111000,[.raw 2 0x375f57f 10 0x12e020904012d020c04]⟩,⟨2,0x31f349cb70c93560,0x1001010121100,[.raw 2 0x1f7775f 32 0x62b012602ac230a1a78183c0e02c50d012b78243c230221181d0a0e020d410f]⟩,⟨2,0x77349fab477da8a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12c02012e020204]⟩,⟨2,0x6df3354836a05c34,0x1101101210001,[.raw 2 0x175ddfd 17 0x12f020b020006192d012b012732221909]⟩,⟨2,0x210d91bf4b0f360e,0x110012000111,[.raw 2 0x35f7fd5 25 0x12d020b0403c22f0c2b07270a21321f0a173c163c1203db11]⟩,⟨2,0x1f63a3769e435ce8,0x100101211000,[.raw 2 0x37ddd7f 21 0x12e02052d1422021d021802160215020e0a0c0f11]⟩,⟨2,0x95779b1a97f6ef8c,0x1000110121100,[.raw 2 0x1fd775f 48 0x52e052d012b6e243223021a1818020f0a0e0a0c4115042b01c3230220011e511d011c021a01160113290e020d01cd17]⟩,⟨2,0x5cafe3c558ce68e2,0x110101020011,[.raw 2 0x35ddff5 32 0x12b78243c230221181d0a0e020d410f062b012602ac230a1a78183c0e02c50d]⟩,⟨2,0x2649ac094a393e0,0x1011012000111,[.raw 2 0x1d77fd5 19 0x52f052d052c022102180216040e0f0f012e02]⟩,⟨2,0x488e6c45b67075e4,0x10010201111,[.raw 2 0x3df7f55 25 0x2d2e5f2d022b01c8220220161f02192816019611012f020b04]⟩,⟨2,0x1319741ba437c3b8,0x110010201110,[.raw 2 0x35f7f57 17 0x192d012b01273222320b190b012f020004]⟩,⟨2,0x5f689d4c578ac7e0,0x1011010200111,[.raw 2 0x1d77fd5 21 0x52d1422021d021802160215020e0a0c0f11012e02]⟩,⟨2,0x40d0ef55c174618,0x111001020011,[.raw 2 0x357dff5 48 0x42b01c3230220011e511d011c021a01160113290e020d01cd17052e052d012b6e243223021a1818020f0a0e0a0c4115]⟩]
def pts : List (ProductTerm t66.length) := [(0x2bf3669048801ea58,0,16),(0x528b12b789a0c4c8,0,40),(0x2b2e1b796774d4ae8,11,18),(0x82a9fb26a25bfaa4,11,31),(0x33b4d837c8fc11e28,11,36),(0x3bee4490d4a483950,12,14),(0x1635d7660f16efebc,12,17),(0x5d3eb461a60018c88,12,18),(0x40b5e17b5f8846eac,12,19),(0x3c014f11affdb6bfc,12,22),(0xaa84cc6ffc3e5536,12,43),(0x199a753771966123e,12,47),(0xdabc4d48a6a46784,14,14),(0x11ea9d153b7a078b4,14,20),(0x54522b4bb351108c,14,22),(0x285b0f1a6fdf8f22c,14,24),(0x6ef0fff71b07052c,14,29),(0x574e742eb3392168,15,36),(0x10638eada83ab24c,15,43),(0x8e53893a9cf8eae1c,16,36),(0x634cb12438eca974,16,43),(0x2a988e50f10506cf0,17,36),(0xa5d622563c45fcc08,18,34),(0x1b764622021f58,18,40),(0x6f0ebb7e2e083e74,18,43),(0xba42397b9fb4577a,18,44),(0x3ac51728286514c0e,18,46),(0x4a59136cd09e911d0,18,47),(0xee693f568efb514,19,29),(0x230a16fd85fb62954,19,34),(0x13fab8500594a77d34,20,34),(0x938913b6550dc5a0,20,35),(0x3417d77be3e64e8e,20,43),(0x501b40c9bccb4605c,20,47),(0x168c640e47915b610,22,34),(0x199c4e4dcc5bff3a6,22,44),(0x18b263d10c3a78564,22,47),(0x138de4f5f56b91a14,23,34),(0x150895e0fb23e0fe4,24,24),(0xee693f568efb514,24,25),(0x4e448009d31f71d18,24,34),(0x632404cca3449e418,24,35),(0x2e4a352768a3ed90,24,43),(0x9fc2a40e7783dff60,24,45),(0x4fdb957252b87c644,24,46),(0x1eb719c7caf820fd8,24,47),(0x180b302580529de4,27,27),(0xc452a28a8a6b2887c,27,36),(0x1665d31210fdb51fc,27,46),(0x223f382193e47caa0,28,36),(0xf0dfbd3c601de2d4,29,29),(0x7bff33f14659cb4b8,29,35),(0x68d34266de39d0a,29,39),(0x1df6bd4c2c8a0652,29,43),(0x9193ab43887861494,29,45),(0x195120315f2f777be,29,47),(0x3fb8e5fadec62f0c,30,36),(0x18363a3e13f1699a8,31,36),(0x39a41016e765ea,31,40),(0x16e1dd338933db630,32,36),(0x109dad37a3ef1380,32,39),(0x4de04322ef5d7f25c,33,34),(0x20c6093f022e3728,33,43),(0x3930591948e401b4,34,40),(0x44ebbb59888d0856,36,39),(0xc77658c40794144,36,43),(0x253690f62d8f674,39,39),(0x31b8c79f11f990,40,43),(0x901a2839427ec9,40,45),(0x4b7278e43d306d,40,46),(0x1faafa5e295fbc6,41,43),(0x8f8ab7918e0f225,43,44),(0x13a6cc08198245cc,43,47),(0x5d211cbdcfda2bbd,44,44),(0x218b2f1d2e1464358,47,47)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 2
def width : ℕ := 89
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
theorem conclusion : AffineWireTree.Solves t66 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C01.N66

namespace W113Vega13.C01
open FlatCases
theorem solve4 : AffineWireTree.Solves t4 goal := N4.conclusion
theorem solve5 : AffineWireTree.Solves t5 goal := N5.conclusion
theorem solve3 : AffineWireTree.Solves t3 goal := AffineWireTree.combine t3 l3 goal solve4 solve5
theorem solve6 : AffineWireTree.Solves t6 goal := N6.conclusion
theorem solve2 : AffineWireTree.Solves t2 goal := AffineWireTree.combine t2 l2 goal solve3 solve6
theorem solve9 : AffineWireTree.Solves t9 goal := N9.conclusion
theorem solve10 : AffineWireTree.Solves t10 goal := N10.conclusion
theorem solve8 : AffineWireTree.Solves t8 goal := AffineWireTree.combine t8 l8 goal solve9 solve10
theorem solve12 : AffineWireTree.Solves t12 goal := N12.conclusion
theorem solve13 : AffineWireTree.Solves t13 goal := N13.conclusion
theorem solve11 : AffineWireTree.Solves t11 goal := AffineWireTree.combine t11 l11 goal solve12 solve13
theorem solve7 : AffineWireTree.Solves t7 goal := AffineWireTree.combine t7 l7 goal solve8 solve11
theorem solve1 : AffineWireTree.Solves t1 goal := AffineWireTree.combine t1 l1 goal solve2 solve7
theorem solve17 : AffineWireTree.Solves t17 goal := N17.conclusion
theorem solve18 : AffineWireTree.Solves t18 goal := N18.conclusion
theorem solve16 : AffineWireTree.Solves t16 goal := AffineWireTree.combine t16 l16 goal solve17 solve18
theorem solve22 : AffineWireTree.Solves t22 goal := N22.conclusion
theorem solve25 : AffineWireTree.Solves t25 goal := N25.conclusion
theorem solve26 : AffineWireTree.Solves t26 goal := N26.conclusion
theorem solve24 : AffineWireTree.Solves t24 goal := AffineWireTree.combine t24 l24 goal solve25 solve26
theorem solve27 : AffineWireTree.Solves t27 goal := N27.conclusion
theorem solve23 : AffineWireTree.Solves t23 goal := AffineWireTree.combine t23 l23 goal solve24 solve27
theorem solve21 : AffineWireTree.Solves t21 goal := AffineWireTree.combine t21 l21 goal solve22 solve23
theorem solve29 : AffineWireTree.Solves t29 goal := N29.conclusion
theorem solve30 : AffineWireTree.Solves t30 goal := N30.conclusion
theorem solve28 : AffineWireTree.Solves t28 goal := AffineWireTree.combine t28 l28 goal solve29 solve30
theorem solve20 : AffineWireTree.Solves t20 goal := AffineWireTree.combine t20 l20 goal solve21 solve28
theorem solve35 : AffineWireTree.Solves t35 goal := N35.conclusion
theorem solve38 : AffineWireTree.Solves t38 goal := N38.conclusion
theorem solve39 : AffineWireTree.Solves t39 goal := N39.conclusion
theorem solve37 : AffineWireTree.Solves t37 goal := AffineWireTree.combine t37 l37 goal solve38 solve39
theorem solve40 : AffineWireTree.Solves t40 goal := N40.conclusion
theorem solve36 : AffineWireTree.Solves t36 goal := AffineWireTree.combine t36 l36 goal solve37 solve40
theorem solve34 : AffineWireTree.Solves t34 goal := AffineWireTree.combine t34 l34 goal solve35 solve36
theorem solve42 : AffineWireTree.Solves t42 goal := N42.conclusion
theorem solve43 : AffineWireTree.Solves t43 goal := N43.conclusion
theorem solve41 : AffineWireTree.Solves t41 goal := AffineWireTree.combine t41 l41 goal solve42 solve43
theorem solve33 : AffineWireTree.Solves t33 goal := AffineWireTree.combine t33 l33 goal solve34 solve41
theorem solve44 : AffineWireTree.Solves t44 goal := N44.conclusion
theorem solve32 : AffineWireTree.Solves t32 goal := AffineWireTree.combine t32 l32 goal solve33 solve44
theorem solve46 : AffineWireTree.Solves t46 goal := N46.conclusion
theorem solve47 : AffineWireTree.Solves t47 goal := N47.conclusion
theorem solve45 : AffineWireTree.Solves t45 goal := AffineWireTree.combine t45 l45 goal solve46 solve47
theorem solve31 : AffineWireTree.Solves t31 goal := AffineWireTree.combine t31 l31 goal solve32 solve45
theorem solve19 : AffineWireTree.Solves t19 goal := AffineWireTree.combine t19 l19 goal solve20 solve31
theorem solve15 : AffineWireTree.Solves t15 goal := AffineWireTree.combine t15 l15 goal solve16 solve19
theorem solve52 : AffineWireTree.Solves t52 goal := N52.conclusion
theorem solve53 : AffineWireTree.Solves t53 goal := N53.conclusion
theorem solve51 : AffineWireTree.Solves t51 goal := AffineWireTree.combine t51 l51 goal solve52 solve53
theorem solve55 : AffineWireTree.Solves t55 goal := N55.conclusion
theorem solve57 : AffineWireTree.Solves t57 goal := N57.conclusion
theorem solve58 : AffineWireTree.Solves t58 goal := N58.conclusion
theorem solve56 : AffineWireTree.Solves t56 goal := AffineWireTree.combine t56 l56 goal solve57 solve58
theorem solve54 : AffineWireTree.Solves t54 goal := AffineWireTree.combine t54 l54 goal solve55 solve56
theorem solve50 : AffineWireTree.Solves t50 goal := AffineWireTree.combine t50 l50 goal solve51 solve54
theorem solve59 : AffineWireTree.Solves t59 goal := N59.conclusion
theorem solve49 : AffineWireTree.Solves t49 goal := AffineWireTree.combine t49 l49 goal solve50 solve59
theorem solve63 : AffineWireTree.Solves t63 goal := N63.conclusion
theorem solve64 : AffineWireTree.Solves t64 goal := N64.conclusion
theorem solve62 : AffineWireTree.Solves t62 goal := AffineWireTree.combine t62 l62 goal solve63 solve64
theorem solve65 : AffineWireTree.Solves t65 goal := N65.conclusion
theorem solve61 : AffineWireTree.Solves t61 goal := AffineWireTree.combine t61 l61 goal solve62 solve65
theorem solve66 : AffineWireTree.Solves t66 goal := N66.conclusion
theorem solve60 : AffineWireTree.Solves t60 goal := AffineWireTree.combine t60 l60 goal solve61 solve66
theorem solve48 : AffineWireTree.Solves t48 goal := AffineWireTree.combine t48 l48 goal solve49 solve60
theorem solve14 : AffineWireTree.Solves t14 goal := AffineWireTree.combine t14 l14 goal solve15 solve48
theorem solve0 : AffineWireTree.Solves t0 goal := AffineWireTree.combine t0 l0 goal solve1 solve14
theorem solved : ChildRouter.SolvesCell 1 := CanonicalCaseTable.transfer 1 true solve0
end W113Vega13.C01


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

private theorem solve (c : Fin 32) (hc : flag c 1 = false ∧ flag c 2 = false ∧ flag c 0 = false ∧ flag c 3 = false ∧ flag c 4 = true) : SolvesCell c := by
  fin_cases c
  · exact False.elim ((by decide : ¬ (flag (0 : Fin 32) 1 = false ∧ flag (0 : Fin 32) 2 = false ∧ flag (0 : Fin 32) 0 = false ∧ flag (0 : Fin 32) 3 = false ∧ flag (0 : Fin 32) 4 = true)) hc)
  · exact C01.solved
  · exact False.elim ((by decide : ¬ (flag (2 : Fin 32) 1 = false ∧ flag (2 : Fin 32) 2 = false ∧ flag (2 : Fin 32) 0 = false ∧ flag (2 : Fin 32) 3 = false ∧ flag (2 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (3 : Fin 32) 1 = false ∧ flag (3 : Fin 32) 2 = false ∧ flag (3 : Fin 32) 0 = false ∧ flag (3 : Fin 32) 3 = false ∧ flag (3 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (4 : Fin 32) 1 = false ∧ flag (4 : Fin 32) 2 = false ∧ flag (4 : Fin 32) 0 = false ∧ flag (4 : Fin 32) 3 = false ∧ flag (4 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (5 : Fin 32) 1 = false ∧ flag (5 : Fin 32) 2 = false ∧ flag (5 : Fin 32) 0 = false ∧ flag (5 : Fin 32) 3 = false ∧ flag (5 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (6 : Fin 32) 1 = false ∧ flag (6 : Fin 32) 2 = false ∧ flag (6 : Fin 32) 0 = false ∧ flag (6 : Fin 32) 3 = false ∧ flag (6 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (7 : Fin 32) 1 = false ∧ flag (7 : Fin 32) 2 = false ∧ flag (7 : Fin 32) 0 = false ∧ flag (7 : Fin 32) 3 = false ∧ flag (7 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (8 : Fin 32) 1 = false ∧ flag (8 : Fin 32) 2 = false ∧ flag (8 : Fin 32) 0 = false ∧ flag (8 : Fin 32) 3 = false ∧ flag (8 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (9 : Fin 32) 1 = false ∧ flag (9 : Fin 32) 2 = false ∧ flag (9 : Fin 32) 0 = false ∧ flag (9 : Fin 32) 3 = false ∧ flag (9 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (10 : Fin 32) 1 = false ∧ flag (10 : Fin 32) 2 = false ∧ flag (10 : Fin 32) 0 = false ∧ flag (10 : Fin 32) 3 = false ∧ flag (10 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (11 : Fin 32) 1 = false ∧ flag (11 : Fin 32) 2 = false ∧ flag (11 : Fin 32) 0 = false ∧ flag (11 : Fin 32) 3 = false ∧ flag (11 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (12 : Fin 32) 1 = false ∧ flag (12 : Fin 32) 2 = false ∧ flag (12 : Fin 32) 0 = false ∧ flag (12 : Fin 32) 3 = false ∧ flag (12 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (13 : Fin 32) 1 = false ∧ flag (13 : Fin 32) 2 = false ∧ flag (13 : Fin 32) 0 = false ∧ flag (13 : Fin 32) 3 = false ∧ flag (13 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (14 : Fin 32) 1 = false ∧ flag (14 : Fin 32) 2 = false ∧ flag (14 : Fin 32) 0 = false ∧ flag (14 : Fin 32) 3 = false ∧ flag (14 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (15 : Fin 32) 1 = false ∧ flag (15 : Fin 32) 2 = false ∧ flag (15 : Fin 32) 0 = false ∧ flag (15 : Fin 32) 3 = false ∧ flag (15 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (16 : Fin 32) 1 = false ∧ flag (16 : Fin 32) 2 = false ∧ flag (16 : Fin 32) 0 = false ∧ flag (16 : Fin 32) 3 = false ∧ flag (16 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (17 : Fin 32) 1 = false ∧ flag (17 : Fin 32) 2 = false ∧ flag (17 : Fin 32) 0 = false ∧ flag (17 : Fin 32) 3 = false ∧ flag (17 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (18 : Fin 32) 1 = false ∧ flag (18 : Fin 32) 2 = false ∧ flag (18 : Fin 32) 0 = false ∧ flag (18 : Fin 32) 3 = false ∧ flag (18 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (19 : Fin 32) 1 = false ∧ flag (19 : Fin 32) 2 = false ∧ flag (19 : Fin 32) 0 = false ∧ flag (19 : Fin 32) 3 = false ∧ flag (19 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (20 : Fin 32) 1 = false ∧ flag (20 : Fin 32) 2 = false ∧ flag (20 : Fin 32) 0 = false ∧ flag (20 : Fin 32) 3 = false ∧ flag (20 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (21 : Fin 32) 1 = false ∧ flag (21 : Fin 32) 2 = false ∧ flag (21 : Fin 32) 0 = false ∧ flag (21 : Fin 32) 3 = false ∧ flag (21 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (22 : Fin 32) 1 = false ∧ flag (22 : Fin 32) 2 = false ∧ flag (22 : Fin 32) 0 = false ∧ flag (22 : Fin 32) 3 = false ∧ flag (22 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (23 : Fin 32) 1 = false ∧ flag (23 : Fin 32) 2 = false ∧ flag (23 : Fin 32) 0 = false ∧ flag (23 : Fin 32) 3 = false ∧ flag (23 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (24 : Fin 32) 1 = false ∧ flag (24 : Fin 32) 2 = false ∧ flag (24 : Fin 32) 0 = false ∧ flag (24 : Fin 32) 3 = false ∧ flag (24 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (25 : Fin 32) 1 = false ∧ flag (25 : Fin 32) 2 = false ∧ flag (25 : Fin 32) 0 = false ∧ flag (25 : Fin 32) 3 = false ∧ flag (25 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (26 : Fin 32) 1 = false ∧ flag (26 : Fin 32) 2 = false ∧ flag (26 : Fin 32) 0 = false ∧ flag (26 : Fin 32) 3 = false ∧ flag (26 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (27 : Fin 32) 1 = false ∧ flag (27 : Fin 32) 2 = false ∧ flag (27 : Fin 32) 0 = false ∧ flag (27 : Fin 32) 3 = false ∧ flag (27 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (28 : Fin 32) 1 = false ∧ flag (28 : Fin 32) 2 = false ∧ flag (28 : Fin 32) 0 = false ∧ flag (28 : Fin 32) 3 = false ∧ flag (28 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (29 : Fin 32) 1 = false ∧ flag (29 : Fin 32) 2 = false ∧ flag (29 : Fin 32) 0 = false ∧ flag (29 : Fin 32) 3 = false ∧ flag (29 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (30 : Fin 32) 1 = false ∧ flag (30 : Fin 32) 2 = false ∧ flag (30 : Fin 32) 0 = false ∧ flag (30 : Fin 32) 3 = false ∧ flag (30 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (31 : Fin 32) 1 = false ∧ flag (31 : Fin 32) 2 = false ∧ flag (31 : Fin 32) 0 = false ∧ flag (31 : Fin 32) 3 = false ∧ flag (31 : Fin 32) 4 = true)) hc)

theorem group : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro w h1 h2 h0 h3 h4 hn hm hp h10 h30 h43 hP hQ hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hQ
  have hw : Admissible w := ⟨hn, hm, hp, h10, h30, h43, hP, hQ', hI⟩
  have hs : SparseHalf w := by
    apply route (P := fun c => flag c 1 = false ∧ flag c 2 = false ∧ flag c 0 = false ∧ flag c 3 = false ∧ flag c 4 = true) solve w hw
    refine ⟨?_ , ?_ , ?_ , ?_ , ?_ ⟩
    · rw [reconstruct]
      simp only [chosen, pair1, decide_eq_false (not_le.mpr h1)]
    · rw [reconstruct]
      simp only [chosen, pair2, decide_eq_false (not_le.mpr h2)]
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

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1.H3 := W113Vega13.ReleaseChild.group
