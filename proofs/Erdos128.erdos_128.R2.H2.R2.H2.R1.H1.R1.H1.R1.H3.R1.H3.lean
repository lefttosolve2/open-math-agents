import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1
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


namespace W113Vega13.C09
open QuadraticCertificate FlatCases
def t0 := roots 9 true
def l0 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1 := AffineClosure.positive t0 l0
def t82 := AffineClosure.negative t0 l0
def l1 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2 := AffineClosure.positive t1 l1
def t37 := AffineClosure.negative t1 l1
def l2 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t3 := AffineClosure.positive t2 l2
def t14 := AffineClosure.negative t2 l2
def l3 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t4 := AffineClosure.positive t3 l3
def t5 := AffineClosure.negative t3 l3
def l5 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t6 := AffineClosure.positive t5 l5
def t11 := AffineClosure.negative t5 l5
def l6 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t7 := AffineClosure.positive t6 l6
def t10 := AffineClosure.negative t6 l6
def l7 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t8 := AffineClosure.positive t7 l7
def t9 := AffineClosure.negative t7 l7
def l11 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t12 := AffineClosure.positive t11 l11
def t13 := AffineClosure.negative t11 l11
def l14 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t15 := AffineClosure.positive t14 l14
def t30 := AffineClosure.negative t14 l14
def l15 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t16 := AffineClosure.positive t15 l15
def t23 := AffineClosure.negative t15 l15
def l16 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t17 := AffineClosure.positive t16 l16
def t22 := AffineClosure.negative t16 l16
def l17 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t18 := AffineClosure.positive t17 l17
def t21 := AffineClosure.negative t17 l17
def l18 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,-1]
def t19 := AffineClosure.positive t18 l18
def t20 := AffineClosure.negative t18 l18
def l23 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t24 := AffineClosure.positive t23 l23
def t27 := AffineClosure.negative t23 l23
def l24 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,1,1,1,-1]
def t25 := AffineClosure.positive t24 l24
def t26 := AffineClosure.negative t24 l24
def l27 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t28 := AffineClosure.positive t27 l27
def t29 := AffineClosure.negative t27 l27
def l30 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t31 := AffineClosure.positive t30 l30
def t32 := AffineClosure.negative t30 l30
def l32 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t33 := AffineClosure.positive t32 l32
def t36 := AffineClosure.negative t32 l32
def l33 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t34 := AffineClosure.positive t33 l33
def t35 := AffineClosure.negative t33 l33
def l37 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t38 := AffineClosure.positive t37 l37
def t69 := AffineClosure.negative t37 l37
def l38 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t39 := AffineClosure.positive t38 l38
def t58 := AffineClosure.negative t38 l38
def l39 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t40 := AffineClosure.positive t39 l39
def t49 := AffineClosure.negative t39 l39
def l40 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t41 := AffineClosure.positive t40 l40
def t48 := AffineClosure.negative t40 l40
def l41 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,1]
def t42 := AffineClosure.positive t41 l41
def t45 := AffineClosure.negative t41 l41
def l42 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t43 := AffineClosure.positive t42 l42
def t44 := AffineClosure.negative t42 l42
def l45 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t46 := AffineClosure.positive t45 l45
def t47 := AffineClosure.negative t45 l45
def l49 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t50 := AffineClosure.positive t49 l49
def t53 := AffineClosure.negative t49 l49
def l50 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t51 := AffineClosure.positive t50 l50
def t52 := AffineClosure.negative t50 l50
def l53 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t54 := AffineClosure.positive t53 l53
def t57 := AffineClosure.negative t53 l53
def l54 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t55 := AffineClosure.positive t54 l54
def t56 := AffineClosure.negative t54 l54
def l58 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t59 := AffineClosure.positive t58 l58
def t66 := AffineClosure.negative t58 l58
def l59 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t60 := AffineClosure.positive t59 l59
def t61 := AffineClosure.negative t59 l59
def l61 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t62 := AffineClosure.positive t61 l61
def t63 := AffineClosure.negative t61 l61
def l63 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t64 := AffineClosure.positive t63 l63
def t65 := AffineClosure.negative t63 l63
def l66 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t67 := AffineClosure.positive t66 l66
def t68 := AffineClosure.negative t66 l66
def l69 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t70 := AffineClosure.positive t69 l69
def t81 := AffineClosure.negative t69 l69
def l70 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t71 := AffineClosure.positive t70 l70
def t74 := AffineClosure.negative t70 l70
def l71 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t72 := AffineClosure.positive t71 l71
def t73 := AffineClosure.negative t71 l71
def l74 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t75 := AffineClosure.positive t74 l74
def t78 := AffineClosure.negative t74 l74
def l75 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t76 := AffineClosure.positive t75 l75
def t77 := AffineClosure.negative t75 l75
def l78 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t79 := AffineClosure.positive t78 l78
def t80 := AffineClosure.negative t78 l78
def l82 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t83 := AffineClosure.positive t82 l82
def t96 := AffineClosure.negative t82 l82
def l83 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t84 := AffineClosure.positive t83 l83
def t87 := AffineClosure.negative t83 l83
def l84 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t85 := AffineClosure.positive t84 l84
def t86 := AffineClosure.negative t84 l84
def l87 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t88 := AffineClosure.positive t87 l87
def t91 := AffineClosure.negative t87 l87
def l88 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t89 := AffineClosure.positive t88 l88
def t90 := AffineClosure.negative t88 l88
def l91 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t92 := AffineClosure.positive t91 l91
def t95 := AffineClosure.negative t91 l91
def l92 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t93 := AffineClosure.positive t92 l92
def t94 := AffineClosure.negative t92 l92
def l96 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t97 := AffineClosure.positive t96 l96
def t118 := AffineClosure.negative t96 l96
def l97 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t98 := AffineClosure.positive t97 l97
def t109 := AffineClosure.negative t97 l97
def l98 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t99 := AffineClosure.positive t98 l98
def t108 := AffineClosure.negative t98 l98
def l99 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t100 := AffineClosure.positive t99 l99
def t101 := AffineClosure.negative t99 l99
def l101 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t102 := AffineClosure.positive t101 l101
def t107 := AffineClosure.negative t101 l101
def l102 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t103 := AffineClosure.positive t102 l102
def t104 := AffineClosure.negative t102 l102
def l104 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t105 := AffineClosure.positive t104 l104
def t106 := AffineClosure.negative t104 l104
def l109 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t110 := AffineClosure.positive t109 l109
def t115 := AffineClosure.negative t109 l109
def l110 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t111 := AffineClosure.positive t110 l110
def t114 := AffineClosure.negative t110 l110
def l111 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t112 := AffineClosure.positive t111 l111
def t113 := AffineClosure.negative t111 l111
def l115 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t116 := AffineClosure.positive t115 l115
def t117 := AffineClosure.negative t115 l115
def l118 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t119 := AffineClosure.positive t118 l118
def t124 := AffineClosure.negative t118 l118
def l119 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t120 := AffineClosure.positive t119 l119
def t123 := AffineClosure.negative t119 l119
def l120 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t121 := AffineClosure.positive t120 l120
def t122 := AffineClosure.negative t120 l120
def l124 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t125 := AffineClosure.positive t124 l124
def t126 := AffineClosure.negative t124 l124
def l126 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t127 := AffineClosure.positive t126 l126
def t132 := AffineClosure.negative t126 l126
def l127 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t128 := AffineClosure.positive t127 l127
def t131 := AffineClosure.negative t127 l127
def l128 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t129 := AffineClosure.positive t128 l128
def t130 := AffineClosure.negative t128 l128
def l132 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t133 := AffineClosure.positive t132 l132
def t136 := AffineClosure.negative t132 l132
def l133 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t134 := AffineClosure.positive t133 l133
def t135 := AffineClosure.negative t133 l133
end W113Vega13.C09

namespace W113Vega13.C09.N4
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4.length := ⟨by decide +kernel⟩
def p : Fin 8 → CachedRows.Data := ![⟨2,0x6d6a45be579e7239e8da,0x1100100111200,[.raw 2 0x17df57f 8 0x12f020c04012a02]⟩,⟨2,0x51a1a06c39ad2245a9d0,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12d02012f020604]⟩,⟨2,0x7e92cd7d27cdfc1f2612,0x110020001110,[.raw 2 0x35fff57 29 0x13002012b0a2a14251e24021b06190618061702150213021202112d19]⟩,⟨2,0x5dfd1dda2e6314d1c24,0x100101111200,[.raw 2 0x37dd57f 8 0x12f020604012d02]⟩,⟨2,0x1c408cfeb985db6349be,0x100100111200,[.raw 2 0x37df57f 8 0x12f02012d020604]⟩,⟨2,0x12fa569106b240ad31d8,0x110101020011,[.raw 2 0x35ddff5 32 0x12c78243c230221181d0a0e020d410f062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x4589cc35c9e413acb74,0x1001121110001,[.raw 2 0x1f5d5fd 29 0x12b0a2a14251e24021b06190618061702150213021202112d19013002]⟩,⟨2,0xace274481c1705c9246,0x1011011020011,[.raw 2 0x1d75ff5 35 0x1fa2d212c032601af25058a2401821d64191e1701a0151e14640e5a0d05d519012f02]⟩]
def pts : List (ProductTerm t4.length) := [(0x19f0aef5bf8cfeb108ba,3,40),(0x1d113254f18fe0895ff14,12,19),(0xb6ce73efe681f6c5d558,12,30),(0x288190fc0398baf38922,12,44),(0x975b4ca032c0f97c3e,13,47),(0x36a91db854808aa260b0,14,47),(0x15065fc62c049a0bf9b34,14,48),(0x50d39624667b5c3432e,15,44),(0x715be27b727ccfee81a,16,44),(0xf5e56c676b1dd33b0a86,16,47),(0xb2e61d29d277f75e732,16,48),(0x13b4a4785fb93b1687c4,17,17),(0xea4fbe1734423832de8,17,19),(0x4aa8fca438d122b9648,17,25),(0x55a57477aa7d63b71336,17,48),(0x643b684ac82258101a4,18,27),(0x157c39b2787dd1d3db38,18,29),(0x2dae9e2dfaa3f228bc0,18,32),(0xae46e0a2a96c04ffd6,18,38),(0x4b4e0b3ab1ffd987e64,18,40),(0xecc965f459cf910199da,18,42),(0xb903c2f0e1cee4f9f5a,18,44),(0x140465107e3c51c707312,18,45),(0x2349bddd60b3b02b7146,18,48),(0x128ead9295427d9a3324,19,24),(0x2d96a34320b814a57660,19,25),(0x3139536c0a3192c90e1c,19,29),(0x27e4a1241f234f5aaee8,19,32),(0x14013e3bc6b7fbfad62,19,38),(0x3033dc4723b18d0c9ec,19,43),(0xb1b5e12fa7357a49f50,20,23),(0x19aa18b777a96be906a4,20,24),(0x4c0e2f6b857c853a8190,20,25),(0x27609a6062929ec1e330,20,27),(0x1e2e5cf10f99574f8928,20,30),(0x4fe5f6e0ccfd1be1b624,20,39),(0x53e15b71ec8a9202a4fc,20,42),(0x9751e0351f4d79da838,20,43),(0x477b7c392eba392b5620,21,21),(0x138e6b6b1121d0cad48,21,25),(0xd1f1fb3a362a44eee870,21,35),(0x2d8e06de7c2d9b1660828,21,36),(0x56d6a35b65b29250876,22,40),(0xb6ba6190888935efefac,22,45),(0x3b77aaf781ecdac0986c,22,46),(0x1c1b1d84ed99cc310a38,22,48),(0x345deabc103eeec97a18,23,42),(0x6cec4c65a9e3831fe5c,25,25),(0x2b33081400dc378398a,25,43),(0x8291da40a8bb6178a06,25,44),(0x52dbabb6dca5b3f3c3b8,25,45),(0x585b3ad62a0f79bab450,26,36),(0x9bbd89ca7ddf6dc9faa4,28,36),(0x1f25e85bb2c649286554,29,29),(0x3808f801a5d1fdb9b220,29,30),(0xad21955f0ddb496a55e0,29,34),(0x122b5d15fcfc98ccf14,29,40),(0xe3772dd90a7bd4e8e916,29,46),(0x604510c3f14433338dc,29,47),(0x6046c0fdc4d36f22d27a,29,48),(0x23b61fff6902a189b63c,30,32),(0x1491f8557344ebb03828c,30,36),(0xd4068628d2f810757b4,31,45),(0x72c0c5fcc2db664d0008,32,35),(0x7a30f7d99af555207cc4,32,36),(0x8288b91b53c27633588,32,44),(0x112bf74eec7bb4d13e00,33,36),(0x490e312418ea3e75a088,33,48),(0x3f4a60500341e72ccca,35,41),(0x15bd0e1c431c085f8926,35,44),(0x26d436976e7f242400ec,36,38),(0x1aa52929cf4bb8e11398,36,41),(0x3db6d55504f00e3d2fd0,36,43),(0x123a5fa8f148b640cbfe,36,44),(0xf9a9d3de9ec45ac8d917,37,39),(0x1e06affed8082e1c8b0d,37,44),(0xf1b44e1a1c1a8858818,40,42),(0x1b6786c1bd0bf0d4c84,43,44),(0x44f3f111d3e8acd05,44,44),(0x1e95fae7a3b797077ef5,44,47),(0x84a62b00ac32c466630,44,48),(0x8df9a95a84744807d2ae,45,46),(0x147b0ed9d2db4f0b39fe6,46,48),(0x263dbbef1f2f70681294,48,48)]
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
theorem conclusion : AffineWireTree.Solves t4 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N4

namespace W113Vega13.C09.N8
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8.length := ⟨by decide +kernel⟩
def p : Fin 21 → CachedRows.Data := ![⟨2,0x19063def5f4a0d80cf17fe,0x1100101111200,[.raw 2 0x17dd57f 25 0x532052e012c6424282302200219021216110a0e3715013102]⟩,⟨2,0xb8aaa3e64d49fba116acde,0x1100100111200,[.raw 2 0x17df57f 8 0x12f020c04012a02]⟩,⟨2,0x722f1f0fe6991ea5da2df2,0x1100101111002,[.raw 2 0x17dd57f 23 0x532052e012c642428230220021918120a0e3713013102]⟩,⟨2,0x4292635a2b894fc2caa68,0x1101001210001,[.raw 2 0x177ddfd 8 0x133022304012702]⟩,⟨2,0x69bec4a621792edb09ad3e,0x110010000112,[.raw 2 0x35f7fd7 8 0x12e020130020304]⟩,⟨2,0x280fa9bbb4ac23108c2022,0x110010001112,[.raw 2 0x35f7f57 8 0x12e020304013002]⟩,⟨2,0x2b556b95e9c39e4838c000,0x1001101111002,[.raw 2 0x1f5d57f 8 0x130020304012e02]⟩,⟨2,0x3ca00e641b0db06406e5f0,0x1101201010001,[.raw 2 0x177ddfd 6 0x13302012702]⟩,⟨2,0x377bffec2b4ff1c9663174,0x1101101010002,[.raw 2 0x175ddff 12 0x13302013102240223020308]⟩,⟨2,0x47747e26a19290d2bb8c56,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12d02012f020604]⟩,⟨2,0x4837094b5e690a75cae4f8,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020133022304]⟩,⟨2,0x15a168ceda06f615752cb0,0x10110001112,[.raw 2 0x3dd7f57 12 0x13102240203060133022304]⟩,⟨2,0x68c1921877c67fb298928,0x10210101110,[.raw 2 0x3df7757 6 0x12702013302]⟩,⟨2,0x4c9aa65bc39d382a4e51e,0x1101001111002,[.raw 2 0x177d57f 28 0x72c02de230420021e041a0216019412480e040d02ed130131022404]⟩,⟨2,0x3e4de7f399ea0282297776,0x10010101112,[.raw 2 0x3df7757 12 0x13102240223020308013302]⟩,⟨2,0x62f270a9b636a0cb591a0,0x1001010121100,[.raw 2 0x1f7775f 44 0x62c012602ac230a1a78183c0e02c50d1932092c012b07b62403c2230a200a1f01c81d0a135a0e0a0d048d17]⟩,⟨2,0x1b430ae22a3599295b6586,0x110101020011,[.raw 2 0x35ddff5 44 0x1932092c012b07b62403c2230a200a1f01c81d0a135a0e0a0d048d17062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x72aa35d4d8e755991f910,0x1011011020011,[.raw 2 0x1d75ff5 27 0x533052d012c052a05251424021d021906150214060d1917012f02]⟩,⟨2,0x24a06deddf067f92744132,0x11011020011,[.raw 2 0x3d75ff5 13 0x12c192a01291907012f020c04]⟩,⟨2,0xec4a1850b091284ca615c,0x1000110121100,[.raw 2 0x1fd775f 55 0x3232322e052c012b012604a62401c8230a196e180a171411280e02c519042c01c3230220011e511d011c021a01160113290e020d01cd17]⟩,⟨2,0x11b411a98a4bcb0fefd0c2,0x111001020011,[.raw 2 0x357dff5 55 0x42c01c3230220011e511d011c021a01160113290e020d01cd173232322e052c012b012604a62401c8230a196e180a171411280e02c519]⟩]
def pts : List (ProductTerm t8.length) := [(0xaeb8d2d4ebef915c7a340,1,38),(0x1ab92e7e70a6eacb7c4c70,13,25),(0x150be41f8bba7026046040,14,14),(0xe423443f070fe5f0f154e,14,44),(0x1b458e96755451704bf6c82,14,46),(0x1c03c3b69db0b3659d43348,14,49),(0x162d898eec67d445669320,15,44),(0x4a498218286a8c56b1ee34,16,21),(0x6826907223a05100a363e8,16,32),(0xa19960c7110e21991f274,16,43),(0x10bd4b9f8153d39cd904ce,16,44),(0x92117756bc655d0d6db8cc,16,49),(0x40fe5528e4c3b59d7afd74,16,50),(0xd5e071dfb9040c52cb5b0,17,25),(0x26cdf18e8b8130c8e069e0,17,29),(0x3314dcc0ac894eaa02f14,17,44),(0x4a3b80dfda7f34e579f04a,17,46),(0x6381ba65a9347129cc1366,17,47),(0x14666e83cdd381c9530d22,18,40),(0x302154433e46e85fca2f4,18,44),(0x5ffae0ec63e59b5073b34e,18,49),(0x207a530a22a2cb7e8655a4,19,25),(0x657745b1d147b0be55c60,19,43),(0xe9e23bf88355202c28f56,19,44),(0x5a4dc4fc6783c50b438d28,20,25),(0x65d71c3e3b819eaa8fb7a2,20,37),(0x119e5a82fc3c6a3b3d1097a,20,50),(0x4a498218286a8c56b1ee34,21,25),(0xb70f9f2a183415806c8532,21,37),(0x48d508b304e13bca760d6,21,44),(0x566e819ccb61998b7bc70,22,37),(0xe6ea80afa363e6e1f27a84,22,50),(0x11ead7d64640ec1450ad354,23,35),(0x5611b9a110fbae628c1704,23,37),(0x140526f268a223c0cd1952,23,49),(0x2f75827c1cc49753dbc4a4,24,25),(0x3e6096cb7e22a59702982c,24,30),(0xbce1f594d5a90e6bcebf4,24,32),(0xf6fa7a5bcafc365119764a,24,47),(0x17110009cc834c7142e2c8,25,29),(0x11a29151fd2e1bc04e328,25,38),(0x5f9fb53ea320aacef1dca,25,43),(0x3b0362df2c279af24b9374,26,36),(0x94c1b958ccb479231aa76,26,44),(0x664fb99b6e0f123e60a224,27,30),(0x222fb71c59d48a45bb7f6,27,44),(0x25b1942813fb4e1ee707098,28,36),(0xf5f5594ebbec0d10890e,28,37),(0x773f671db2f50799ba5ca0,29,29),(0x6091fff8668657787aa1f0,29,30),(0x8f30f935ed763e4c3649c,29,51),(0x6bc5886d38aa9c14ca7eec,30,30),(0x750a8022a58a599191dba0,30,32),(0x197ce6c45720949d46c6800,30,36),(0xb9feca1447c4c7e6ed5b4,30,44),(0xcea5e00f61b2cb050e141c,31,37),(0x45006d6afd7c508b6b444,31,44),(0xa40027f82567941e394262,31,49),(0xbeda034eaff4ecd2abeb64,32,36),(0xf41c7fb82d076401d9262,33,44),(0xf9f7d755940fa2be13d3f4,33,46),(0xe2f83ba83dfd9e6058170,36,38),(0x47611ee87b210b9aed4b20,36,41),(0x216cd2850da8f16fd8dc1c4,36,47),(0x54291b9edc47b50dbfe5,40,42),(0x3c3f35f458aa458aebf41,40,44),(0x16bb4d805c54c0fa10e288,40,48),(0x300dd64b39271f124552a4,40,49),(0x58384f4242d32ed05b1f3,41,48),(0x2eca5ac270a04b2d492e07,43,50),(0xd343241a8c3acd811e9e32,50,50)]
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
theorem conclusion : AffineWireTree.Solves t8 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N8

namespace W113Vega13.C09.N9
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9.length := ⟨by decide +kernel⟩
def p : Fin 16 → CachedRows.Data := ![⟨2,0xd78e153c358b0ade65b6,0x110010000112,[.raw 2 0x35f7fd7 8 0x12e020130020304]⟩,⟨2,0x3038b9cafcfb4598fea6,0x1100101111200,[.raw 2 0x17dd57f 25 0x532052e012c6424282302200219021216110a0e3715013102]⟩,⟨2,0x55424329f8de17a38e08,0x110010001112,[.raw 2 0x35f7f57 8 0x12e020304013002]⟩,⟨2,0x4a8b18d3a2f6faf7ccda,0x1100101111002,[.raw 2 0x17dd57f 23 0x532052e012c642428230220021918120a0e3713013102]⟩,⟨2,0x541a823e39fe1d80d5ac,0x1001101111002,[.raw 2 0x1f5d57f 8 0x130020304012e02]⟩,⟨2,0x19adafd79c806e298c908,0x1100100111200,[.raw 2 0x17df57f 8 0x12f020c04012a02]⟩,⟨2,0x5c0d6c311458651f562a,0x110010201110,[.raw 2 0x35f7f57 8 0x133020b04013002]⟩,⟨2,0xb64f26f8955dd05a03dc,0x10010201110,[.raw 2 0x3df7f57 26 0x133023730372e032b4125021b02151a131a121a11021001be15]⟩,⟨2,0x2ef6b9c8448236a1f208,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12d02012f020604]⟩,⟨2,0x1e1a51e4125bc3119ffa,0x1011011000211,[.raw 2 0x1d75ff5 8 0x12a020c04012f02]⟩,⟨2,0x8f847235554a150565c0,0x1101101210001,[.raw 2 0x175ddfd 26 0x3730372e032b4125021b02151a131a121a11021001be15013302]⟩,⟨2,0x878e42b6e1f3623dcee8,0x1101001111002,[.raw 2 0x177d57f 28 0x72c02de230420021e041a0216019412480e040d02ed130131022404]⟩,⟨2,0x4c16671b0cbb14e5b1c,0x10110000112,[.raw 2 0x3dd7fd7 28 0x131022404072c02de230420021e041a0216019412480e040d02ed13]⟩,⟨2,0x35cac2a542a9eea7d94,0x110101020011,[.raw 2 0x35ddff5 44 0x1932092c012b07b62403c2230a200a1f01c81d0a135a0e0a0d048d17062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x18495905a4a7351ed34,0x1001010121100,[.raw 2 0x1f7775f 44 0x62c012602ac230a1a78183c0e02c50d1932092c012b07b62403c2230a200a1f01c81d0a135a0e0a0d048d17]⟩,⟨2,0x8bd266c886414337de1a,0x11011020011,[.raw 2 0x3d75ff5 13 0x12c192a01291907012f020c04]⟩]
def pts : List (ProductTerm t9.length) := [(0x581d7b4fa65829d35578,1,38),(0x5727cd3886c73eefc3b94,12,22),(0x210d63fb35b9d07c4376,13,44),(0x8fb36ead5c3929301b8c,14,29),(0x12017aed9f16f4743c9c,14,44),(0x32ad9d1256cc253663de0,14,46),(0xb4feb292c9d9680076c,14,49),(0x277404e3016026da613e,15,44),(0x10278431c043814d35eac,16,32),(0xd300ac7963d41c1935c,16,43),(0x4108c8d0f38fb53a30e6,16,44),(0x966a34e3f8c33ed7b586,16,45),(0x39eb70b753949d59c333a,16,49),(0x1c9ddfc50c73fb24e352c,17,47),(0x1938dd5c6da39f0636f8,18,40),(0xcf50b1927128cd70ccc,18,44),(0x2f7cf3f5018fd44d7178,19,24),(0x54ffcd46d9b479e1a83c,19,25),(0x54d0e0cf0f66d4e7488c,19,29),(0x18c301438253e584956a,19,44),(0xad8750a319d93bc9ac50,19,46),(0x15136a49b1fafcbd51b42,19,47),(0xf2ca07a73cc7533ffa48,20,25),(0xd7c980b0c8210f45d88e,20,37),(0xd37f17cc4fa7387522c,20,41),(0x7f42c720062fd946d78,20,43),(0x25aebd99c77f32153a7a,20,46),(0x3fb9450c9e8ea524eb9c4,20,51),(0xae0dbf3f24a6f9b1f4f2,21,37),(0x1856ceb50936cc998d2,22,45),(0x25b272a5217e84ad68a8,23,23),(0x4460e3ecc385a4f4286,23,40),(0xe8d5d0e7691d32fcbe14,23,51),(0x30429d3ca06ea82869c4,24,24),(0xad8a18330bf726a0bc,24,25),(0x4cbafe955f7b91a3fd9c,24,47),(0x60d8056977b1c31adb5c,25,29),(0x9fef05af676a6ac4310,25,41),(0xfe152b432d86e4584c,25,43),(0x1881382e19a33378ac310,25,45),(0x25809aaa7fc318b0237ca,25,48),(0x2de59d223d3a31858e84,26,36),(0x14f1c86ccf2c9bcb8c2,26,44),(0xbf2c566b6d4383872df0,27,27),(0x39789e72540808d6ee40,27,29),(0xa45bf6184bf018259d48,27,30),(0x1d90cc8fdeddf9430f8,27,44),(0x9a96a38870b96a282a48,28,36),(0x1256f15620a8d9f416ce,28,37),(0x242813d762137e9024c4,28,44),(0x13f7eee4dfa2c3973dc4,29,29),(0x108d471774fb755066fd0,29,30),(0x4f724e0bd4031e72c91c,29,46),(0x37807811bf9e012559dd8,30,36),(0x25642f8c8203206c23b8,30,44),(0x161e6e9e0019ffb241002,31,37),(0x537a5f71035e715c91a,31,44),(0x434fa61f7887946ff580,31,49),(0xd1bcf606feccc6786ff4,32,37),(0x179f8adb7c1511af1c146,33,46),(0x18cbbe940e58f92dbb02,36,38),(0x54aa1e2073d0aa1026c,36,40),(0xc046229d3dff762281aa,36,41),(0xb6fe3f7d851da7134f8ba,36,47),(0xbafa00acf2584a23b52a,36,51),(0xa3d3edf68d6153cc459,38,51),(0x42b512b32f219c78daf2,40,48),(0x3ac408f5369a6bbd55d1,40,49),(0x26e72d7e2f499bd7f857,41,51),(0x4673a104c6f70520585,43,44),(0x2118521b542b51d7fc,44,44),(0x295ab2d52ec3010bbaa90,45,46),(0x1c0f5b96684027b52a623,45,50),(0xd0c2af23a406a25d54d1,46,48),(0x33f31598f2e4ee6fb42b6,50,50)]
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
theorem conclusion : AffineWireTree.Solves t9 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N9

namespace W113Vega13.C09.N10
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10.length := ⟨by decide +kernel⟩
def p : Fin 24 → CachedRows.Data := ![⟨2,0x160bd51a8b090ee1cbb9df0,0x1100101111200,[.raw 2 0x17dd57f 34 0x172c022b119824089a2314200a1f14190a150a1203d6111e1001e60e099719013102]⟩,⟨2,0x165961fc6b8a2aae084df9f0,0x100101111002,[.raw 2 0x37dd57f 12 0x13202240223020308012d02]⟩,⟨2,0x11829be1ef6cbf0300c1c7f0,0x1100101111002,[.raw 2 0x17dd57f 32 0x172c022b119824089a2314200a1f14190a1503e0121e1001e60e099717013102]⟩,⟨2,0x4b3c46e6e60d93681552df00,0x1100100111200,[.raw 2 0x17df57f 8 0x12f020c04012a02]⟩,⟨2,0x94fd213efe7f9d0a5b17cf0,0x110010001112,[.raw 2 0x35f7f57 8 0x12e020304013002]⟩,⟨2,0x5775a74ed2ba70536455be0,0x1101001210001,[.raw 2 0x177ddfd 10 0x1320223020c06012702]⟩,⟨2,0xc72c7a2c492d9ea9bae3b20,0x1101201010001,[.raw 2 0x177ddfd 8 0x132020c04012702]⟩,⟨2,0x251b28f58e2b72d1e240f710,0x101201010001,[.raw 2 0x377ddfd 25 0x13202052c01fa24042102190217341536143610020f028913]⟩,⟨2,0x23301acfca761ca1207a1dc0,0x110010000112,[.raw 2 0x35f7fd7 8 0x12e020130020304]⟩,⟨2,0x1847b52e7dafe2131e36f180,0x100100111200,[.raw 2 0x37df57f 8 0x12f02012a020c04]⟩,⟨2,0xb9f58a749dc8260fb666a70,0x10110201110,[.raw 2 0x3dd7f57 10 0x1270201320223020c06]⟩,⟨2,0xe8ed7aed33e2da6dff3d20,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12d02012f020604]⟩,⟨2,0x570ce350fcec49b2d87a700,0x110101020011,[.raw 2 0x35ddff5 32 0x12c78243c230221181d0a0e020d410f062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0xf3fdb5ad8e3bf5de3517bf0,0x10010101112,[.raw 2 0x3df7757 14 0x131022402230203080132020c04]⟩,⟨2,0x4958075219220ff4987d410,0x10110001112,[.raw 2 0x3dd7f57 14 0x131022402030601320223020c06]⟩,⟨2,0xeb56b073f5d184a864d6500,0x1010110001112,[.raw 2 0x1dd7f57 12 0x12d02240203060132022304]⟩,⟨2,0xc03d63603d1b67be9856030,0x101001111002,[.raw 2 0x377d57f 12 0x1320223020306012d022404]⟩,⟨2,0x22b881c93cd090c59f26380,0x101001110002,[.raw 2 0x377d5ff 12 0x132022304012d0224020306]⟩,⟨2,0xb727bdfcd3618b40066d650,0x101101020001,[.raw 2 0x375dffd 27 0x132025f2d042c02212820021a2819021502142810020f020d6917]⟩,⟨2,0x18f63eb93a16f0cf1f71d90,0x1011011000211,[.raw 2 0x1d75ff5 8 0x12a020c04012f02]⟩,⟨2,0x109b9afb390da074d8e0b5c0,0x11011020011,[.raw 2 0x3d75ff5 13 0x12c192a01291907012f020c04]⟩,⟨2,0x5cc9dd7a1496d3e178faa30,0x1011011020011,[.raw 2 0x1d75ff5 29 0x530052d012c052a05251424021d021904150214020e060d1919012f02]⟩,⟨2,0x17826f41045fc332661aef0,0x1011010020011,[.raw 2 0x1d77ff5 13 0x192d012c01291907012f020604]⟩,⟨2,0xb845436cd3d77951c4d59b0,0x1010010121100,[.raw 2 0x1df775f 17 0x192d012c012632243223190b0132020104]⟩]
def pts : List (ProductTerm t10.length) := [(0x49505b5c80a8f67ff5ae47a0,14,14),(0x388436c03d290d398620030,14,44),(0x38a0295a7b0d9ae7ebfdbad0,14,46),(0xf2ffbce54973538ae221bc0,15,36),(0x6c778f35c2b30a01c64cd2e,15,44),(0x2476af39c36b7dcdb03dfa0,16,21),(0x18bbca530347e893219e500,16,32),(0x155a61e0a211c6383241dd40,16,33),(0x7dcc5e0e69fbe015280ae6c0,16,36),(0x302bc7599af37a418248d20,16,38),(0x71cc43d4226a0bf4705c780,16,43),(0x83f31f764394e1b4c362432,16,44),(0x24f0019c5e78957675f54a0,17,43),(0xe14d875b3fe9132ae71940,18,40),(0xb7148acc4301e5aef97b372,18,44),(0xbb85ad70cd38be41c6b7b20,18,48),(0x8e8e813c395b701074332020,18,50),(0x1d4f1bef8af9ff25616f9c80,19,25),(0x1e89801c846297ee915d7620,19,32),(0x44a9a3b4a3c7d6f39021acc0,19,36),(0x461b3891154915df1108cc0,19,48),(0x256e00bd50da42a488998ea0,20,21),(0x1bd7f7c9efcd29d12e42f900,20,25),(0x4e6f2b91214db27298cf48a0,20,30),(0x2be731588b96352a2dfa960,20,38),(0x7fef7dcd916ed28a9edf00,20,44),(0xa83002b42c67fe478e85be0,21,22),(0x5060b5323e96b4b55ecd920,21,25),(0x2661443e3460f81144b1b60,22,25),(0x44b8b394a0647cc641b20970,22,37),(0x113cfc6b7c64f57317be462,22,44),(0xc3459ac230a85c0a3c481840,23,35),(0x127ae2aa1dd9739795887910,24,46),(0x213339b30738fdca96620770,24,47),(0x6027779f902aab690541a0,25,25),(0x2659404e5f647ede9e64a50,25,41),(0x39fbcb1f63de5402d26963c0,26,36),(0x64758d2b9ddfa37c1b0df34,26,44),(0x885ea4acf65f39cc5eb160,27,30),(0x172fa930ab30c7dbee50fb2,27,44),(0x3f7e11abbdf7e2c2a829db40,27,50),(0x6bbbf24350871a827148d800,28,36),(0x131351a51b4a89deab857f0,28,37),(0xa8174f2800d5e8af20a0c60,29,29),(0xf947ceee42b5cc65d536ca0,29,30),(0x118a1b872f520d8d0c79110,29,41),(0x320cf1a38782cc37edc3fee,29,44),(0x4f25e2f511b9f195b38fc3e0,29,50),(0x1c3d411196f62ede6eb07660,30,31),(0x37266b3cc096107d9fdca1c0,30,32),(0x170d3dff0a7c46a58933fa60,30,36),(0x6054e7adc21247f66d7e660,31,31),(0x2a328b3b05d80820248d0930,31,46),(0x296e799adefa3b850f35ed00,31,50),(0x2ee2d05d8701c2665956aa0,33,36),(0x5371e35080b23657e7e7d46,33,44),(0x52a87f231dc66462bfef45e0,33,46),(0x16793d840b64076b1fb4de60,35,43),(0x1ac1590006293bf45d46ea00,36,38),(0x17bf40f25f76321d73a57c90,36,41),(0x679067219f7d8b0765b30f,38,44),(0x5f380853b41fad13701ebe8,38,47),(0x3bed99550f78940e6a8f40,40,40),(0x118c3ca17dbc6fd48ff5bbb0,40,42),(0x83ead721091880cbcf0d20,40,44),(0x586934d3a38810143fca360,40,48),(0x27cec0de143d293d6a513f8,40,50),(0x920e9f9335fa8f20aba057,41,44)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 1
def width : ℕ := 116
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
end W113Vega13.C09.N10

namespace W113Vega13.C09.N12
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12.length := ⟨by decide +kernel⟩
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4350568d0209165a36ad60,0x1100100111200,[.raw 2 0x17df57f 10 0x131012f012d06012a02]⟩,⟨2,0x54b4fd4b1dc90d01914aa0,0x2100101111000,[.raw 2 0x37dd57f 6 0x13102012d02]⟩,⟨2,0x30564e1d7aadf601ba3e7c,0x210010000111,[.raw 2 0x3df7fd5 8 0x12e020131020904]⟩,⟨2,0x256267e2feeff27f50d3f8,0x1001201110001,[.raw 2 0x1f7d5fd 6 0x13002013202]⟩,⟨2,0x13bf4d5e7ba704e8ca1b2c,0x110010001112,[.raw 2 0x35f7f57 8 0x12e020304013002]⟩,⟨2,0x294dad3d70ff3d82060c02,0x110210001110,[.raw 2 0x35f7f57 6 0x13202013002]⟩,⟨2,0x11a109a6030cf8d232e24e,0x110010000112,[.raw 2 0x35f7fd7 8 0x12e020130020304]⟩,⟨2,0x1a9d639903df998b3f8a24,0x100100111200,[.raw 2 0x37df57f 10 0x12f020131012d012a06]⟩,⟨2,0xba95dadf3fa6712d30540,0x110101020011,[.raw 2 0x35ddff5 38 0x1963101962e062c012902ac240a21781d3c1502c511062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x4d030bed5086661e74c12,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12d020131012f012a06]⟩,⟨2,0x1d8cf1fede8ac99467f496,0x1001010121100,[.raw 2 0x1f7775f 38 0x62c012602ac230a1a78183c0e02c50d01963101962e062c012902ac240a21781d3c1502c511]⟩,⟨2,0x15cc39346a61277412ef2e,0x1011011020011,[.raw 2 0x1d75ff5 29 0x530052d012c052a05251424021d021904150214020e060d1919012f02]⟩,⟨2,0x507c27a9e7c9b88584174,0x111001020011,[.raw 2 0x357dff5 53 0x42c01c3230220011e511d011c021a01160113290e020d01cd1701c83101af2e082c022b0390240a1e01aa1850150a100a0e03a915]⟩]
def pts : List (ProductTerm t12.length) := [(0x19b5a53c6824787d7ac64,1,38),(0xcb51f432c07f0552d83408,12,16),(0x7d28be3bd1c023bdbd37e8,12,19),(0x869dbb762c4739771bcfe,13,44),(0x1685dcb37ca1c9bffe7c4c,14,19),(0x141e11ce9ef893aaa21e2,14,44),(0x2dd32ffa35c14b15654e92,14,46),(0x4cd256d16602f020d3e08,15,44),(0x2efafb497f1983477ce918,16,29),(0x80581ffb2d97ab2a5f1ae8,16,35),(0x13b8aeb283743791884116,16,44),(0xda0c13dcfd2d3b4462b6f6,16,45),(0x1326aaac09bb6d70788984,17,29),(0x6a4f877a73b74e0ca1e1ea,17,47),(0x3d7674b36e4a8a7df789f0,17,49),(0x906915a5654ac6a7f3a66,17,50),(0x28ce87f160067e82c5d0,18,18),(0x3b1bfb90d813a8f8705a74,18,29),(0x1df5a73885befbaf1e93c,18,40),(0x74e414a982b289633bd88,18,44),(0xd2d47d340e65bc86bb28c,19,29),(0x159f6c82b276b2f3f60bf8,19,49),(0x23de3449fb485a902cc7a8,20,24),(0x13345a3b3d343e82dfbb64,20,25),(0x858e63ee5db8184c34d24,20,32),(0xa722694a5857260d0be9a0,20,34),(0x19d64e1ba896ffc388050e8,20,35),(0x450e68f710df0c9c3b1b8,20,41),(0x34764bacd00adfd6c0696,20,43),(0x11ba77cbb6fb2ae2e4e4f8,20,47),(0x1b77521f4b88e0adaa508a,20,48),(0x27d835c67387f7121d2184,22,36),(0x4940f992346cc9894ee58,22,40),(0x8045ce5d9e0758f133f702,22,45),(0x211966744d275c00af3dd2,22,48),(0x8e456f3da359d08d73c2c,24,25),(0x6545ba0697fba8fa78fa8,24,30),(0xcf3c267c06644e1c78e0,24,39),(0x461b840fb9da9a2f476e38,24,47),(0xe853e9e7bd885a5228630,25,25),(0xd730266a22c55f53d6898,25,32),(0x2a6f63caf1ad2364a84712,25,45),(0x1ea8e7911598cc8b8bc0ea,25,46),(0x36b6a52d2114b3842715a,26,44),(0x6065343f3377af34849c8,27,44),(0xa1b30c550c76666ff31592,27,50),(0x7c26f43f950f1d7c102790,28,36),(0x36d8d7f855a3232dd2b8,28,40),(0x9ff8e09476a840aeb1d2,28,44),(0x528591232e21cba66a1cd0,29,29),(0x126d47503cff0980377e40,29,30),(0x100be265d818487d21fddb4,29,35),(0x806ff699cb4ca8d8b50788,29,49),(0xc41f5e91d98513ad5b3a80,30,36),(0x43f2a2ef690ea551c5d0,30,44),(0x1c181f1e2835b2ab733fb6,30,47),(0xd6f45d716b5ead5444e498,30,50),(0x3aedfa41b29366ef37546e,31,37),(0x6b0af957bdf98f40b0a6,31,40),(0x3795b9caf7dec69545fcc,31,44),(0x333b4dc6c36f82465405f0,31,46),(0x68a4f0be9314fa769d2e04,32,49),(0x4917278b8a63dbd28114d8,33,35),(0x1ea4f07a062347025073b4,34,43),(0x1c3508e7a01687d674c8c6,34,48),(0x110bf56a0aeab1c7bafd0d4,35,36),(0xd155c357b6bb4af68d5f4,35,41),(0xba2f703ffa121d4a356c,35,43),(0x1eb7a365cc05ec5c44cb99c,35,45),(0x27bd9234253648ab91eda8,36,41),(0xbd272a5cd139d3170daed3,37,42),(0x386eecf2528fa92a862ef,38,50),(0xaf80cd62fba92435863d87,39,39),(0xeddbb7a452d102af4582,40,42),(0x47c62904aa805d08a807,40,44),(0x1083f73ffc8186d4ce3ee4,40,48),(0xe71258138134c2895811,43,44),(0x8b9da3525c11a03e1e409,44,46),(0x194f572df5102731220e80e,47,49)]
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
theorem conclusion : AffineWireTree.Solves t12 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N12

namespace W113Vega13.C09.N13
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t13.length := ⟨by decide +kernel⟩
def p : Fin 19 → CachedRows.Data := ![⟨2,0x12e40af3d05730aed138e,0x2100101111000,[.raw 2 0x37dd57f 6 0x13102012d02]⟩,⟨2,0x8287a5c85e8aa0870580,0x1001101111200,[.raw 2 0x1f5d57f 21 0xf320530012c142a28240215081412112d11012e02]⟩,⟨2,0x248f3c7cb4c5d0d0cbe52,0x1100100111200,[.raw 2 0x17df57f 10 0x131012f012d06012a02]⟩,⟨2,0xe5f80d8b46a675f5d898,0x1101001210001,[.raw 2 0x177ddfd 8 0x132020b04012702]⟩,⟨2,0x53b9fc2102b14587fe14,0x1001001110002,[.raw 2 0x1f7d5ff 31 0x13202048d2e082c022b01962401961f321d3218018214018212141004bf15]⟩,⟨2,0x8421ea9ecff2dc9aac12,0x1001001210001,[.raw 2 0x1f7ddfd 29 0x13202192f192e0b2c012903f422781e0a1c6e1b0a1a0a14781004d817]⟩,⟨2,0x5f3be4cf4ec28072250a,0x110010000211,[.raw 2 0x35f7ff5 21 0x12e020f320530012c142a28240215081412112d11]⟩,⟨2,0x12fdca088d774cef30830,0x110010000112,[.raw 2 0x35f7fd7 19 0x12e020f321930012c081f021508140a122d0f]⟩,⟨2,0xb5efc5c1e408e38b9bee,0x210010000111,[.raw 2 0x3df7fd5 8 0x12e020131020904]⟩,⟨2,0xc1c0f7502ec2d24b8b4,0x2011010000111,[.raw 2 0x3d77fd5 6 0x12d02013102]⟩,⟨2,0x102142020c98e53083290,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020132020b04]⟩,⟨2,0x86fe5976d34f27d26f5a,0x111001020011,[.raw 2 0x357dff5 53 0x42c01c3230220011e511d011c021a01160113290e020d01cd1701c83101af2e082c022b0390240a1e01aa1850150a100a0e03a915]⟩,⟨2,0x4b204fc9a8db74d330ce,0x110110001112,[.raw 2 0x35d7f57 31 0x48d2e082c022b01962401961f321d3218018214018212141004bf15013202]⟩,⟨2,0x973a0198e26f298ae882,0x110110201110,[.raw 2 0x35d7f57 29 0x192f192e0b2c012903f422781e0a1c6e1b0a1a0a14781004d817013202]⟩,⟨2,0x10b9c08f89033b8e1d5b8,0x1001010121100,[.raw 2 0x1f7775f 38 0x62c012602ac230a1a78183c0e02c50d01963101962e062c012902ac240a21781d3c1502c511]⟩,⟨2,0xbc20fae6dee9bb7eaa7a,0x1001001111002,[.raw 2 0x1f7d57f 21 0x1320203040a2e0a24011d011b0118011401120a0f]⟩,⟨2,0x151b01562f983baa5926,0x11110201110,[.raw 2 0x3d57f57 12 0x12702090401320131012e06]⟩,⟨2,0x481bbc743b969df33a00,0x100100111200,[.raw 2 0x37df57f 21 0x12f020f320530012c142a282402150814120e2d11]⟩,⟨2,0xf31277f0f4fbb97c5394,0x11011020011,[.raw 2 0x3d75ff5 15 0x12c192a012919070131012f012d06]⟩]
def pts : List (ProductTerm t13.length) := [(0x3a7d5760058781b78716,1,38),(0xa4661a04064bb5fb7c2,9,40),(0xc7a4ecd218fb965262ce,13,46),(0x642b0b64ccf93fcdf17c,14,29),(0x10becc069a23744e6604,14,44),(0xcd3f5d462233122d56,15,44),(0x1743f06fc4d53e4babb10,16,16),(0xedc49e01373f159dc8fc,16,29),(0x1d86c6558ffa4d18bfc2,16,43),(0x52fbfd26f18028b1d7c8,16,44),(0x4b17ee465d0641192e702,16,45),(0x100a1175d7a2981629094,17,17),(0x1d9d298a9633693c2110,17,19),(0xa4da1419e803d06edc46,17,49),(0xe5a5c71b628e4498035c,18,18),(0xf6d7763eeb3beb41e9fc,18,29),(0x8587760ea8dc2976bfc,18,40),(0x234210e51b24f37b17c0,18,43),(0x1637a710dc72e8481448,18,44),(0x9b64d60e5fb72289a486,18,50),(0x7d9dda667d471db55160,19,29),(0x3ffa30dc8050c293ef10,19,49),(0x5be51843fb547d50ca34,20,21),(0x137c181d0afa9417242c8,20,25),(0x1e434ba8f067d680ebaa0,20,32),(0x11c4c74a60f18be224c54,20,35),(0x67b56b07fa99ccb2f859a,20,39),(0x2007ad49ab819cb942da,20,40),(0x69cc8bfea35a4921cf2a,20,41),(0x2546c20e6b1c11b283b8,20,44),(0x25ca52ab898e6cb272f90,20,50),(0x14e730419d3c63070a94,21,44),(0xe168526ebb254200aa54,22,36),(0x57423ae1d7298f8e454,22,40),(0x5d3d4289dc86629d6745c,22,45),(0x63e66334dece82454f4,23,40),(0x14ccb48d9aa5e57c62bd6,23,42),(0x12bd8e440c4a86ea6134,23,44),(0x2561370374eda037cc358,23,46),(0x392369ac256cc666f35da,23,50),(0x7720af3d9eba8ff0d7d8,24,24),(0x21576ca522f883201bf14,24,35),(0x33f1ee5f5c83bcb635bd0,24,47),(0x77138215710305ee2ce4,25,25),(0x502846055bfc945f8b0,25,38),(0xc0350fef46753c00202a,25,42),(0x2e9cb6f66160d0d6c440,26,44),(0x34f7554b4542c76f55b0,27,27),(0x243974d817b1a5b338d48,27,37),(0x8e76e925ec2b10e5074c8,28,36),(0x21724d35554775ddca598,29,29),(0x21b4f29712692ce5c6fa0,29,30),(0x1fdbc03662d0cdacdfd0,29,33),(0x29ac122d5d62cdbde1702,29,49),(0x13eadb034a89872fc22f6,30,42),(0x50edfda7c7d7849fedd6c,31,37),(0x414d5891633d2ca15f988,32,49),(0x59c1ed2a76f7b185aedc,33,44),(0x5bc322f20ab13d6128fbc,33,46),(0x29555cbcb1815357690d,37,43),(0x1308145d1247917a27c,38,44),(0x7ae22a0f3c422eaf9a,40,40),(0x8779ea036754f29e189,40,44),(0x329ff8318cc3e706f129,40,50),(0x9e748d87be65498cb10,41,44),(0x591e3c53c918099af663,41,46),(0xfe98535a65a2082df5d2,41,50),(0x2af1a7eaf09284b05f2f,43,46),(0x47e93b164174c294690c,43,49),(0x43bb121a1698abb44ab7f,47,49)]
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
theorem conclusion : AffineWireTree.Solves t13 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N13

namespace W113Vega13.C09.N19
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t19.length := ⟨by decide +kernel⟩
def p : Fin 9 → CachedRows.Data := ![⟨2,0x7c712f9524cb3128b2ba,0x1020010001110,[.raw 2 0x1ff7f57 29 0x13302012b0a2a14251e220620061d061c021b02150213021202112d19]⟩,⟨2,0x228fd2cfb96f4e9612536,0x2011010000011,[.raw 2 0x3d77ff5 19 0x131020533052e0a2402200219021204110a0f]⟩,⟨2,0x474222f133568be662ea,0x1021010000011,[.raw 2 0x1f77ff5 23 0x1310201260a212020051e051c051a05150513050f6913]⟩,⟨2,0xc06b8784c24ad895d44,0x1001010121100,[.raw 2 0x1f7775f 40 0x62c012602ac230a1a78183c0e02c50d19307d2f7d2e062c012901fa243c200a1f3c1d3c1302ac15]⟩,⟨2,0x1bd8902a9c5d45f65165a,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x83ec6f444cd63c51833e,0x1000110121100,[.raw 2 0x1fd775f 58 0x19337d30642e062c012604a62401c823141e1e190182181e173c11140f03db1b042c01c3230220011e511d011c021a01160113290e020d01cd17]⟩,⟨2,0x4da34a0c17fbedc83e06,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0x19ae42ce79cd723005cd6,0x20010001111,[.raw 2 0x3ff7f55 17 0x1340205320a3105250620021802130a0d]⟩,⟨2,0x6ed9ccbf0c19be55466,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩]
def pts : List (ProductTerm t19.length) := [(0x13b580521ddc52703f98c,6,44),(0xeee6d36a508aef9e3e8,14,24),(0x58adb80338abe78093b8,14,25),(0x2578203ecfd69030d95e0,14,36),(0x2acaa52eae58fdc604b2,14,44),(0xe32fe22b584d33023934,15,36),(0x4c08228839fb13ade161e,15,46),(0x33a1ad4ca59daa1cb43d8,17,24),(0x23a29ea999e7a8775f190,17,25),(0x77670ecf1a87ca4723f8,17,27),(0x1ca7d5fa3da0606e3a200,17,36),(0x3d6be1e18051e94cb9dba,17,46),(0x1c348aeab45d28df8beea,17,50),(0x14f5c3c33448b51eb97e4,18,24),(0x25cfe8eb2f083662dbe4,18,27),(0xc6fa3ed0097e81f2fb00,18,30),(0x11db5dce2ad8126e75084,18,32),(0x210ed1e74387f38549c0,18,43),(0x135b00c5d68c47c6d16,18,44),(0x1f8fd6c5471c0ac5f412c,19,25),(0x127ae7623bc89c5cefb7c,19,27),(0x404269e3a4eeba4620468,19,36),(0x17952f130db03bc072094,19,37),(0xcfd8143f7c8aefe5824,19,43),(0x22a365ef32cbc1b2cc96,19,48),(0x1a2cd0bb165d43b5a2b0e,20,49),(0x28c4248fab410c90420c,21,24),(0xd452fd4573447ebcaea8,21,25),(0xb981c97cb8665a555280,21,27),(0x1c20f053f73a7c3e88668,21,36),(0x8cdb8c99d27725402fec,21,46),(0x32872e052601b58d32e54,21,49),(0xcab22c21fbdbfe8c45a0,22,25),(0x28c2a4f47e121e9e85ae4,22,36),(0x23ec3aa9e810f2616fa4,22,37),(0xf7186f6e5f2f05c37e3c,23,24),(0x42f65db4a958b2de3758,23,27),(0x180a77ea5884f65b6a28,23,28),(0x8a477bf404bd05a53490,23,30),(0x223be43d31a19fe9d774,23,34),(0x1fa974d42d2d896d676e8,23,35),(0x413becf2dad7be6299e,23,37),(0x5f6797cc674969f99f8,23,40),(0x1b0f18cba54276801da,23,44),(0x40d857f52b4bc44dacf0,24,25),(0xac8800f79ab0e0559a70,24,31),(0xc998c6d034269fda9be,24,47),(0x3ca8f231c76ba1c5c47fe,24,51),(0x366eaf3a6180419f590a,25,38),(0xc9d08e7735e3b72e6fa,25,40),(0x1d8a4ca4763287043800,25,43),(0x6355822f8d4948280af1c,25,46),(0xc7ebb392618bf633cd30,26,36),(0x1eea6e80d423caa6e784,27,29),(0x909c72db9ac97cf179b0,27,32),(0x1af53e891f977e1a91e3e,27,42),(0xa9a8e17f34bace1a81c,27,43),(0x1d0ce585e2d77b678a958,28,37),(0x192403fd1f948f77c492,29,43),(0xa4c77c6abe8ec42d8ba,29,49),(0x1a600a56cc5f4388f1bf8,30,35),(0x25170327e9a2c9df758d6,30,42),(0x7b2f7e7de3715386994,30,43),(0x2c8fd81df2bc1db5c9732,31,37),(0x32a307ec1f7bfaed7bae6,31,46),(0xef81809017c593c46d30,32,46),(0x1e16cd68928e72cc79c,33,46),(0x2a56a4b335023e4d0212,36,41),(0x3e3a2e919f6f9d89e2fe,37,39),(0x11da074d60827472163,37,43),(0x570af909217ca0d54dda,37,44),(0x5bbf9d869c8594a445818,37,52),(0x16f19ee5dbdd8f39bb49,38,46),(0x2f34fa21137fd16d2908,38,49),(0xe6a93c51928f5b355,40,44),(0x1b6308fc5619ea7de7d,40,49),(0xe7ead247a04d988f4d0,41,49),(0x9b70ef4d8b26a95589c,43,44),(0x1ead0db6c7e6031b881b,43,46),(0xa4e362ad195539ac9e47,43,49),(0x6253d3c63249b64583f,44,47),(0x7c327a127dd521298a01f,49,49),(0x386123536a4af7e3812b8,50,50)]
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
theorem conclusion : AffineWireTree.Solves t19 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N19

namespace W113Vega13.C09.N20
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t20.length := ⟨by decide +kernel⟩
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1df17db12bf645f1a16e94,0x210010000111,[.raw 2 0x3df7fd5 23 0x12e02143405320f31012c0525081e02140a1208113213]⟩,⟨2,0x6997e66d544b7c5d1fcd8,0x110020000111,[.raw 2 0x35fffd5 23 0x12e027d3401962f062c01263c1e3c183c170a1302ac11]⟩,⟨2,0x1cd87773f2cea2988b739c,0x2010010001110,[.raw 2 0x3df7f57 27 0x1330201aa340f300f2e052b1e241e221c1b1c154412101001ff15]⟩,⟨2,0x135d835e7cb81d1fb3a60,0x1020010001110,[.raw 2 0x1ff7f57 31 0x1330201e134322d0e2b04297d2502de225a20321d01b41c5a1b461506a017]⟩,⟨2,0x9b1eb1ccee0732f656cdc,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x70536bdf3aa96d3d6a994,0x1101001020011,[.raw 2 0x177dff5 11 0x13202012b192701261907]⟩,⟨2,0x6cd02fc73e0b170be22a8,0x1021010000011,[.raw 2 0x1f77ff5 23 0x1310201260a212020051e051c051a05150513050f6913]⟩,⟨2,0x3b50b638137656ad0631c,0x1001121111000,[.raw 2 0x1f5d57f 23 0x7d3401962f062c01263c1e3c183c170a1302ac11012e02]⟩,⟨2,0x4d0cea15c9e593a246d04,0x1001010121100,[.raw 2 0x1f7775f 40 0x62c012602ac230a1a78183c0e02c50d19307d2f7d2e062c012901fa243c200a1f3c1d3c1302ac15]⟩,⟨2,0xafa553525079cb716bb0,0x1000110121100,[.raw 2 0x1fd775f 58 0x19337d30642e062c012604a62401c823141e1e190182181e173c11140f03db1b042c01c3230220011e511d011c021a01160113290e020d01cd17]⟩,⟨2,0x3b03fb0e97ccdd0784ddc,0x121101110001,[.raw 2 0x375d5fd 31 0x1e134322d0e2b04297d2502de225a20321d01b41c5a1b461506a017013302]⟩,⟨2,0x4b19a4b38aab8832a2c94,0x1120100111000,[.raw 2 0x17df57f 27 0x2834053341310a300f2e022c1e241e221a2010120e104117012a02]⟩,⟨2,0x11f98b549f516cf0fa044,0x120101111100,[.raw 2 0x37dd55f 23 0x1260a212020051e051c051a05150513050f6913013102]⟩,⟨2,0x8bc2dc5691a92a2b8ca84,0x2100101111100,[.raw 2 0x37dd55f 19 0x533052e0a2402200219021204110a0f013102]⟩,⟨2,0x4ae610e87399eb3066910,0x110101020011,[.raw 2 0x35ddff5 40 0x19307d2f7d2e062c012901fa243c200a1f3c1d3c1302ac15062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x157e1016a3eb633a209a4,0x1101000120011,[.raw 2 0x177f7f5 15 0x132022204012c192a012632241909]⟩,⟨2,0x388df2cc4c3e2928407c0,0x1100100120011,[.raw 2 0x17df7f5 15 0x1320224022206012c192a01261907]⟩]
def pts : List (ProductTerm t20.length) := [(0x9e002cb1b9fbc0e464258,13,46),(0x71bbd606bcdd19d628610,14,14),(0x3720c9bfcf432a5ca5c88,14,27),(0x3fa28fc056755a46cf280,14,31),(0x1a1a7a0fc957579e2d9ea,14,44),(0x1d992d12032b1959459fc,14,46),(0x1bbf2cefa2191fe680e40,15,30),(0x1cba80bc69ab7b4eb98,15,44),(0xc0b5a2693f4df97b101c4,15,46),(0xe8c55f41a6f5e7e507558,16,16),(0x193e84d8104762e878198,16,30),(0x4e5be2081a4220df4254,16,43),(0x260e42d0c2631a3189f18,17,19),(0xdc47ce3f87603701b1b78,17,24),(0xe3590b404209da10f668,17,38),(0x1ff0a2fe7ec55d6d8244,17,41),(0x17bf98a120620887c6e8a,17,44),(0x17b105a97328a01535728,18,23),(0x1c3ec792fef7907dd4f44,18,40),(0x48b35ffb58db659748494,18,43),(0x37a9d4da9666a9fc49c26,18,44),(0x22705b9f2d201dd3526c48,19,19),(0xaa46dc6e7c5be9f58f658,19,32),(0x240eeb1a2adefba3b9830,20,20),(0xd4d46063e8dd5dec2a228,20,21),(0xa6fb89bd6ae19e75af92,20,44),(0xaa366a2b64847a9d899c8,21,24),(0x3eb848703b6da7e6832c,21,44),(0x371f1d507f3593383b4b8,21,49),(0xc1a69fe7e1ec94bf5df8,22,31),(0x4863f762bd1750a59d28,22,41),(0x23da491fa9820f71b62cdc,22,49),(0x11ac5bdfd7d36cdc9426c0,22,51),(0x13f665df0f3b5a64716a8,23,23),(0x5505ee62f3497883b4c78,24,24),(0x548b443634999d58ea420,24,25),(0x2a8d657df18996200d8,24,26),(0x2f72771a930173a666c9c,24,43),(0x73d1859fa82d21eb360b8,25,27),(0x2465d2d6ed5d4446bf49c,25,43),(0x57a59971dbda8bbd047b0,26,30),(0xd0bcb12ca57a920cb9bd4,26,46),(0x21d82ac1bbbcc4723c2e0,27,27),(0x11daa7af636a200cc1cdd8,27,30),(0x2b7c55262461ac8f1d1c0,27,31),(0x33da90bf3c3537dcf7d8,27,38),(0x27f364b780b4b17457c0,27,44),(0x3268ef72d344d1f5dee18,28,30),(0x159ea896a17476366bba6,28,44),(0x2858bc3ddbae585c73168,29,29),(0x55910ad2c9d0c30685160,29,32),(0xa3eb3786a7f21d95f8a8,29,33),(0x1b6e88a44fcd6b47ceb04,29,44),(0x262aa8209f55b16455fe0,30,30),(0xd0070577b44b5f17cc248,30,32),(0x57260b91669bdc58085ec,30,43),(0xda48365cb2ebae01b780,31,38),(0x11f166ad4cf908f6e734,31,40),(0x1275d6f79b81bc2026857c,31,46),(0x21c82613bd666ba0e36d6,32,44),(0x6734b2786ca0446a52ac6,37,43),(0x3096fe73db5aacc923330,38,39),(0x352e0b543c7634dc3b20,38,42),(0x1d731d27612d65d650c2,38,44),(0x679ee781a313b34c278aa,39,40),(0x2218d27576e286d4dbe2a,40,42),(0x61dfd6643069da46f5ee2,41,42),(0x108f5e0dc55e36f71fd58,41,50),(0x6272a5a3df50e68d82c36,41,51),(0x8823ed1df50287266dd9,43,44),(0xa6277d1fb660289464a62,43,46),(0xa1b003ac7f4d824207470,43,49),(0x108ed27d87cb89856a026,43,50),(0x3c9fc40a246451b6f8788,43,52),(0xd4f91b18984dd6cd0d39f,44,48)]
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
theorem conclusion : AffineWireTree.Solves t20 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N20

namespace W113Vega13.C09.N21
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t21.length := ⟨by decide +kernel⟩
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1c34c0fc539e25c263a,0x1020010000111,[.raw 2 0x1ff7fd5 29 0x130020a331431012c0a250a230620061e041d041c021406110a092319]⟩,⟨2,0x471911070551fbad276,0x1010010000112,[.raw 2 0x1df7fd7 8 0x130020133020304]⟩,⟨2,0x144489eddae8a2d658e,0x1010010001112,[.raw 2 0x1df7f57 8 0x130020304013302]⟩,⟨2,0x6925a8ea29519f028fa,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x440856551be2f57030,0x1101001020011,[.raw 2 0x177dff5 11 0x13202012b192701261907]⟩,⟨2,0xc5bba61060daf6ac0c,0x2011010000011,[.raw 2 0x3d77ff5 35 0x1310219324b30192e062c012804a62401fa230a20141e0a190a12019611280e02de1b]⟩,⟨2,0x1c9fe1f65cc428c4f80,0x101101110002,[.raw 2 0x375d5ff 8 0x133020130020304]⟩,⟨2,0x145f31f94e7f9bcde9e,0x2100101111100,[.raw 2 0x37dd55f 35 0x19324b30192e062c012804a62401fa230a20141e0a190a12019611280e02de1b013102]⟩,⟨2,0x10d73a192610ec96380,0x110101020011,[.raw 2 0x35ddff5 40 0x19307d2f7d2e062c012901fa243c200a1f3c1d3c1302ac15062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x110bbe938d19098ce56,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩]
def pts : List (ProductTerm t21.length) := [(0x1d6d3d1548f657c23be8,6,27),(0x7015e82e9c291bd6b00,13,36),(0x2dca227f993aa6af618,14,25),(0x18e1ea3e53f2a5e171c,14,31),(0xae81b6b89fd998df960,14,36),(0xc00a6f7c2b843e8418,14,44),(0x4296bd438ca59d29e06,14,46),(0x7f485eb59497a4a6e8,16,25),(0x4d5eb88bff9c976ece8,16,31),(0x6dea079578703e52564,17,24),(0x2277216466d6927288c,17,25),(0xa9c65261d50a1f1ae0,17,27),(0x74b5c30f94abbd2918,17,36),(0x56bbf38ec43d21b1a,17,38),(0x8c878b345519f0a9a,17,43),(0x60f7749ac09939330e,17,44),(0x985afa9d9a83f254a8c,17,48),(0x3b19615a3ceabe5dafc,17,50),(0x63ff87bff751b4a2c8,18,23),(0xcc2179cb6a38e89cb8,18,24),(0x531cfd5105dd6e964,18,25),(0xa606045a1d141d0c70c,18,36),(0x943c5d85a3252fbba7a,18,39),(0x182b513d6cbe87c2f4,18,43),(0x11b24b5db656e4235c4,18,48),(0xe7176e7017d53db6fa,19,50),(0x5e5062dc0f6c185e5a2,20,42),(0x14d146ecc1969404492,21,49),(0x8988bbf5960fecd150,22,30),(0x163217a2ef1e7ea2d1c,22,35),(0xa86bf6f617dd7553c16,22,49),(0x220f730ba7712f5ffa8,23,34),(0x149953b21874cde0c78,23,35),(0x1033be400da44b78e08,23,49),(0x13552d16071e87428e4,24,25),(0x391d9bc8f192ba7e6e,24,40),(0x278c0928d70a4c63700,24,47),(0x125a06ba49d745020e34,24,48),(0xe59471c450351e9e1c,25,26),(0x2cc673fcc4c534e4c6,25,40),(0x53f86f951583d73342,25,44),(0x43d95c0123d63a68048,25,46),(0x27210460820c7a5334e,25,50),(0xd4afcb58d585add258,26,30),(0x2aee7842c3d56228e4,27,29),(0x24199330fe4488ba0a0,27,32),(0x245d2de4048934b9078,27,47),(0x642cef0729b653a653a,28,42),(0x2cb179fbf61c35521c,28,44),(0x10ff8f2cf2c84e5550c,29,42),(0x10cd3bbce822a356a2a,30,46),(0x913b73321523b250052,30,51),(0x40c68c340a4022c1e9c,31,35),(0xf9fed35fea4c4396f4,31,37),(0x2666ade078865a41c2,31,40),(0x7e181ee4638c6e67dc,31,44),(0x6d96442c2a550053d2e,31,46),(0xbd727f34e900a249dc,31,49),(0x2c1804dbd788a926cfe,31,50),(0x4360ed7b21547d1ed2,32,44),(0x6230b6e0dde63a7b326,32,46),(0x4636604bffcc845f5ae,32,51),(0x1590ceea503198130a,36,38),(0xf92219d99af4395e6,37,43),(0x8663a91f26ab45ce44,38,42),(0x412ffc21514405598,38,44),(0x10de1ac5e7973e0bf81,38,46),(0x2dbef1f861830d6e96a,39,49),(0x15a64fdf2ab27b6109,40,44),(0x18020541c65f70f829a,40,51),(0x13f7eab9c59968d37b2,41,51),(0x2adf09d5b97ce8b0c95,42,42),(0xf443639ad08d0358b,42,44),(0xdb0bf0fa9f7360dc6db,42,47),(0x3bcede56bc113b33f,43,44),(0x736daa6679d36f730b,43,46),(0x10c9e29e661c0c9a21f,43,49),(0x1c1c6bf9f757eed3a9b,43,50),(0x4e3061c28c3f174d3,44,44),(0x4f042fcda12d4f6bda,44,51),(0x1f1d917dbdfa527209b5,46,48),(0xd9845616c9f75a541ff,50,50)]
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
theorem conclusion : AffineWireTree.Solves t21 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N21

namespace W113Vega13.C09.N22
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t22.length := ⟨by decide +kernel⟩
def p : Fin 10 → CachedRows.Data := ![⟨2,0x482f6eccb7fd7dbb21e20,0x10110201100,[.raw 2 0x3dd7f5f 28 0x13202072c02de230420021e041a02160192130212480e040d02ed15]⟩,⟨2,0x196ba93783ddd13c14d78,0x1020010000111,[.raw 2 0x1ff7fd5 29 0x1300232323231062c01264b250196231e1e3c1d281c0a14321101fa17]⟩,⟨2,0x4e763556e1d3b44b25110,0x2011010000011,[.raw 2 0x3d77ff5 30 0x131020a30052e022c01b42450230420021e041904122a110210120e6919]⟩,⟨2,0x27df4c65c55e21095ab70,0x1101001210011,[.raw 2 0x177ddf5 28 0x72c02de230420021e041a02160192130212480e040d02ed15013202]⟩,⟨2,0x19afd1733dc2087a65708,0x1121001010011,[.raw 2 0x177ddf5 33 0x1a0310a30052f072c4620061d06164613021204110210440e080d01be1b013202]⟩,⟨2,0x123c33822d2f2e16c99b0,0x1001010121100,[.raw 2 0x1f7775f 40 0x62c012602ac230a1a78183c0e02c50d19307d2f7d2e062c012901fa243c200a1f3c1d3c1302ac15]⟩,⟨2,0x8a522c5c37494e1f67b8,0x1021101111000,[.raw 2 0x1f5d57f 25 0x143219311e2f012c0e20021802140a13021208111e15012e02]⟩,⟨2,0x62846f255de45ae9b18d0,0x120010000111,[.raw 2 0x37f7fd5 25 0x12e02143219311e2f012c0e20021802140a13021208111e15]⟩,⟨2,0x1dbc4df4da4d171302940,0x2100101111100,[.raw 2 0x37dd55f 30 0xa30052e022c01b42450230420021e041904122a110210120e6919013102]⟩,⟨2,0x88b10dda2b92dadfda8,0x1021010101100,[.raw 2 0x1f7775f 46 0x2ac3202ac31062c012602ac230a1678113c0e02c51119307d2f7d2e062c012901fa243c200a1f3c1d3c1302ac15]⟩]
def pts : List (ProductTerm t22.length) := [(0x370c4634088f8d4715610,14,19),(0xd9e25e504df68c45e930,14,25),(0x421557dfba09c59864540,14,31),(0x6de7abce253db298e2680,16,48),(0x1513bd94a9ea266ad3be0,17,17),(0x25abbe379b07d880a9a20,17,19),(0x2b685067d9c895fe66800,17,24),(0x1e608fa6057279670cfa0,17,25),(0x636e0b88e4d559605ff80,17,26),(0x13718413a31a9e57d3110,17,31),(0x4e6248624c473a45b1170,18,19),(0x3b6e84fa27cc40cbb9ea0,18,22),(0x714c4f05335a6bfa9780,18,29),(0x22212e61c620e82ed950,18,31),(0x87438b4dea6f60557068,18,41),(0x40bbde03ff23d6d1ca90,18,43),(0x2b6a2e947886c8e3e2398,18,46),(0x1a689a4c00f365cadf560,19,19),(0x123cb1316e583492531b0,19,25),(0x373251ba46ec4a92b8440,19,26),(0xd0ddcf3d9b2568ca870,19,27),(0x43bfbef1a474da2e7ba90,19,30),(0x64a3a41adb160148f7ec0,19,31),(0xd9ad6ba3025e974540,19,38),(0x935bbf8ad33596fdfd80,20,24),(0x78c4af8e793f4ad170440,20,36),(0xe4c69a2ed99fdfba68118,20,49),(0x6adb620c5243698a7a1a0,21,24),(0x49e2fb55691c4c195fb00,21,25),(0x68723c84b177355b12b60,21,27),(0x9ce77c81f944c80bcc26,21,44),(0xcd149578c749fe7adadc0,21,46),(0xd063c0778eb4dcdfdc070,21,49),(0x73dc3d9a60af3703b1f90,22,30),(0x1ebb5204eb1836282d40,22,31),(0xa1f691997039bae9768b0,22,36),(0x792ae682440d8cc6e40,22,37),(0x60219ea8d07c5569b462,22,44),(0x11b75c7ddc5b2e28d471d8,22,49),(0x18b85b7f53b290bf503a,24,44),(0x825407480348017c4a80,25,25),(0x380901d2f46006e8d3eb0,25,35),(0x2402afa3b93e7cda5690,25,43),(0x3d9125c2ddc33dac1ef4,25,44),(0x6372cdd535e0dd8ecca0,26,30),(0x98a61d33c106fa942e9a,26,44),(0xb3466a37fb9ba32510d0,27,30),(0xfa31e2901886b5a8c020,27,32),(0xf1ab0707295672113da0,27,35),(0x97f3a5e7b2a1a07f5ab8,27,44),(0x6b3a7c4066a28545fd2b0,28,36),(0xcde00975181188598e48,28,50),(0x1c53268fda29dc15ce8e0,29,29),(0x1747147f117fdd0aa950,29,50),(0xde126497380f40ef4ab0,30,31),(0x6882f27c7b75acbd7c190,30,42),(0x40bbde03ff23d6d1ca90,30,43),(0xd19212b06bfb53e606e0,31,33),(0xea9f31a709f0e6b70b26,31,44),(0x7a4aee8c8f289ffdf23b0,32,50),(0x8969c194eb502ca6ca00,35,40),(0x6272ced8e34cd3f4fa30,35,43),(0x10b8d727371bfd8112950,36,38),(0xb9df412af938bcd31f28,36,40),(0x1195ca9ce644c52cc69c8,36,41),(0x715fb65b1b10fe8f20c0,36,43),(0x1c07147682ecd56fbadfd0,37,42),(0x1642c64a726e32e28d04,37,43),(0xdbce10d2b0641e10e47,38,44),(0x8aa48ea23bd7d0819ec8,38,49),(0x92a7e435041150e0581c,40,42),(0xdb78551a33d26d888c4,40,44),(0x49e46736d4f4b91d250,40,49),(0x40dafbc3ac1726fc4620,40,50),(0x13bd198b20a8df8b13ac,41,42),(0x9ab89f8af63046f62f6,41,44),(0x537253f4aa99b86072a4,41,50),(0xc99670c56f306b3d194,43,44),(0x3867ab3180aedd2eca280,43,49),(0x64937b089ca3067a2db9,44,46),(0xb0f9ec8f19d43ac3220c,48,49),(0x121e188b3d1089073ea948,50,50)]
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
theorem conclusion : AffineWireTree.Solves t22 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N22

namespace W113Vega13.C09.N25
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t25.length := ⟨by decide +kernel⟩
def p : Fin 8 → CachedRows.Data := ![⟨2,0x324462d085437f143d8,0x110010000211,[.raw 2 0x35f7ff5 12 0x12e0201320131012f020908]⟩,⟨2,0x176868a390328491e60,0x1010010000211,[.raw 2 0x1df7ff5 8 0x130020131020904]⟩,⟨2,0x2c387bf336ce9559dd0,0x1100100111200,[.raw 2 0x17df57f 8 0x132020b04012a02]⟩,⟨2,0xde2cd02fe980d7b98,0x111011020011,[.raw 2 0x3575ff5 29 0x1c833092b032801261e20321e281d0a1c281b50195a0d03a917013202]⟩,⟨2,0x2083ef3d23e3c25e70,0x1000110121100,[.raw 2 0x1fd775f 50 0x32313230012c012832240a191e180a1064111933132c012b06eb230a20051e02ed1d051c05160a150f1301b90e0a0d07b61b]⟩,⟨2,0x13b9215673f33a38,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12f020132020b04]⟩,⟨2,0x8c84c0350e464c648,0x1011012000011,[.raw 2 0x1d77ff5 6 0x12f02013102]⟩,⟨2,0x11f381b4bfcd9bad8e0,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12f0205330a32052e0a220420021d021c020f1411]⟩]
def pts : List (ProductTerm t25.length) := [(0xbc3271297639ea0ca,13,44),(0x1ea517168f16b2138,14,44),(0x52cbc1e97e646a0aea,15,44),(0x1673f560598f71414d0,16,19),(0x28265c0715df32abad0,16,35),(0x3e970537cc171ab7fb0,16,39),(0x231cc90358f56b47728,16,42),(0x40fd0655292e10a3b78,16,50),(0x182501c9e3d1d9fff90,17,19),(0x18dc7fb984ef3f3e,17,44),(0xfbfd5c12a56d0a6920,18,25),(0x1216a8fcaf6434a2420,18,29),(0x317c7f8149a39efb4c0,18,34),(0x1b3fcf70a141b63cd50,18,36),(0xceabffb3b8b6286c0,18,37),(0x513f3353f534c51d428,18,46),(0x9f6ae1ff4fe9f743e50,18,47),(0x2e56463122456ded230,18,51),(0x66a0c19fa7677a1030,19,19),(0x62ded7fbf600987680,19,24),(0x114cd284685221dd280,19,25),(0x60f2237d275f37edb0,19,29),(0x8bcd08bbf7bba84e10,19,30),(0xd15a670decd118f100,19,32),(0x10b424826e0ddcb12b0,19,33),(0x291050480c552ce38,19,38),(0x58f8c150e80a315168,19,44),(0x4a42f1c89830013c198,19,46),(0x3a3f5a0a9caca732400,20,25),(0x3098b552771ce57ecf8,20,37),(0x11b676d99c495d2d7e8,20,50),(0x45829fd5d4e4bd8f7c8,20,51),(0x24ef0262b0bd671600,21,35),(0x14d79a6f04149158990,22,35),(0xbdd33a0821556acc1f0,22,36),(0x530b69200f396733a08,22,47),(0x4b70960673b19fe3f18,22,51),(0xd698e9fd0cb28927c,24,44),(0x385f5f4c5c372aaa90,25,25),(0x5fe7b09daf8bc8da90,25,35),(0x1f5f5b7eaf29211e328,25,37),(0xecd41c920a3a5a4b2,25,44),(0x4bdde302cdcba731150,25,47),(0x4d9a16c11918ce8ef70,25,50),(0x2d73b097af08fbbda0,27,29),(0xbc634a7843ab312cc10,27,36),(0x3128ba332c78a3fb998,27,51),(0x199b612320879499320,28,30),(0x37da96a32d9c77c1650,28,34),(0x95703d9da89d67fcb0,28,36),(0x8a87f2deb905a1250,29,29),(0xdb2d508dd37a4472f0,29,30),(0x2cacfe983d64abab348,29,37),(0x2476f69afa98115c0,29,49),(0xc8c276b1846e4671b0,29,51),(0x53b880308d6e211930,30,32),(0x8087bd1a8c8fb47868,30,39),(0x4fcc4cb4a1c2af5ace0,30,42),(0xa24dda0c762b290a40,30,49),(0x55597e26da3bea30148,30,50),(0xbff9373fb7a8053db90,31,34),(0x64987edbe3fece078b0,31,36),(0x346fbf217d3dcf4b3c,31,44),(0x303184737cd679e7038,31,46),(0x5199174d6d3e1a7f8b8,31,47),(0x23850cbeb53b07e3ee,33,44),(0x1b92ee4eab92f42edb0,33,51),(0x3510024a1213016d698,34,43),(0x9982f8c53e854a8a410,35,48),(0x1f3b560783ea9760d48,36,43),(0x945587513c15727c570,37,39),(0x74b83d7d8f860f389c,37,42),(0x432a41d6f40d592daec,37,49),(0x7a06b051f8d469cd550,37,50),(0x1c314409fd8dba494,43,44),(0xf5d6384ce7fb65fc18,43,47),(0x2fa572f089e0b69e30,43,51),(0x2004e7c9c52c04eb8,44,44),(0x7531ced14338c72325,44,49),(0xad8dc5a0831b53733,44,50),(0x846d54914c927f3ff58,46,46),(0x10045ee27b9250bad304,46,47),(0x6ec9791b0d4f7f33114,50,50),(0x71b86735cc5d8d7e0bc,50,51)]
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
theorem conclusion : AffineWireTree.Solves t25 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N25

namespace W113Vega13.C09.N26
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t26.length := ⟨by decide +kernel⟩
def p : Fin 10 → CachedRows.Data := ![⟨2,0x8fd35c6e11e738ebd5c,0x110010000211,[.raw 2 0x35f7ff5 34 0x12e0208e5332e2c08cc2a012628210a1d0a1914181417281503d61407b61112e019]⟩,⟨2,0x2589696d51ca005ca57a,0x1100100111200,[.raw 2 0x17df57f 8 0x132020b04012a02]⟩,⟨2,0x34b6c6399524ab35d9a,0x11011000211,[.raw 2 0x3d75ff5 8 0x12a020132020b04]⟩,⟨2,0x1fd6780a44881247cdfc,0x110010001112,[.raw 2 0x35f7f57 10 0x12e0203040133020904]⟩,⟨2,0x21b8c795c48314796f92,0x1001101111002,[.raw 2 0x1f5d57f 32 0x5bc331d2c012b05a32a14210a1d1e171e1502ac1404ce120a110bf517012e02]⟩,⟨2,0x9c539bf264dcc19944a,0x1010010000211,[.raw 2 0x1df7ff5 8 0x130020131020904]⟩,⟨2,0xae73e2ddab875eb0f44,0x1011010000211,[.raw 2 0x1d77ff5 6 0x12d02013102]⟩,⟨2,0x3b38184189d8004264c,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12f020132020b04]⟩,⟨2,0x90f2aa7204ae87f606a,0x111011020011,[.raw 2 0x3575ff5 32 0x192e152c0a29012603f4230a1e0a1d0a1c01d21b0a1a0a19780d04bf19013202]⟩,⟨2,0x5f77f187cf391027984,0x110101020011,[.raw 2 0x35ddff5 36 0x1e330f2e012c0221061e121d0610040e020d3213062c012602ac230a1a78183c0e02c50d]⟩]
def pts : List (ProductTerm t26.length) := [(0x234ef7a34b6c522e4ea8,11,17),(0x1a0aa0ff331aebe7e714,11,20),(0x23093cea48fdd07837f4,14,35),(0x606809bd6d575a0522fc,14,46),(0x5f316223a4e1235e9b0,15,44),(0x1b48de3ed783b0135de4,16,17),(0x39fed17de95fa366ac0,16,20),(0x9e22198ff0901943d60,16,22),(0x6394a11294ecdc9a4fc,16,32),(0x9cbe95fa8c53941e6bac,16,35),(0x474dcd97153d27eadf0,16,44),(0x1d659c78184d6f4c7202,16,45),(0x15a1ff8717ecf4468818,16,46),(0x1eebc4e4ac1e5e2a63e,16,48),(0x91165ab329a5544776,16,50),(0x783f437f749c4dfb364,17,34),(0x7dc7f98290d16714b28,17,35),(0x1d7827b54f3eb722a3d,17,44),(0x567661bedc565a2eae6c,18,34),(0x37d0724222e5420c892,18,44),(0x2cc0ab4d04de5fd282a,18,47),(0x129ca3dcfe0dff66c5d4,19,21),(0x3b893dd082fee8e2b5c,19,25),(0x225a9d691881dce62158,19,29),(0x17b32db7f83ec3622b4,19,38),(0x2dfa632e0250f8d9f84,19,41),(0x1fa62df169774c9768b,19,44),(0x1ea77e37d37cae765fbe,19,45),(0x41cfb0494c6ea42133aa,19,50),(0x17e165562973fe01453c,20,24),(0x328e1df69bd4d456314,20,25),(0x26946fead3f4e0865538,20,30),(0x4783141f3ff59ec1975c,20,34),(0x608d497b0878cfb400c0,20,35),(0x189241198e62b639057e,20,37),(0x3c9998a14ab7c79ce1d4,20,46),(0x4207c096e52bb68d9a6,21,37),(0x27e4f5cea4b4dc6a22a,21,44),(0x6a4972e45a2d9ffd570,22,37),(0x40f120e7528d422e12,22,44),(0x5dda7ed78dd85fe6022c,22,47),(0x29fd989d8237d451d2e,23,37),(0x390388d62f88bd4763f8,23,39),(0x1123e1bd29cb873b662,23,44),(0xaa2c9635b740addff14,24,25),(0x18e6de5c015658bc2fc,25,25),(0x42391821a24e64cf08,25,29),(0x17baa7952fbe95892348,25,47),(0x349f56d5acdc2f65168,25,51),(0x17024dfa05695e43244c,27,30),(0xe05248e169b4ceb963,27,44),(0x17d673087f34bf088fb8,28,37),(0x8c37061121f2b7336b,28,44),(0x17d5c305062d90509744,28,47),(0x3281820d35689c75b2b4,29,30),(0xdda334bf640286fcb2,29,40),(0x5ee5c9ecb6037da34e,29,41),(0xc64478196fa4d3f5d3c,30,32),(0xa5faeb6313ab76e4a28,30,39),(0x86e7b2650fc023af79,30,44),(0x390c75acfedaa4b06aa4,30,50),(0x1f5cd6ffeadf980a0bda,30,51),(0x1d3ff47dcba0315cbcd4,31,47),(0x67d0804183f73c2c3c4,33,34),(0x3748d9525e122927eb5,33,44),(0x5ef012977ec3501442f0,33,46),(0x11bf835971f4f05f5d2,34,40),(0x1b0b98f884c2f9c5c8f0,34,43),(0x57d030c7acff294513c0,34,51),(0xe57662aa6ae0c2c5825e,36,39),(0x97c1302882daa667916,36,40),(0x3b797dd12b9196d0866,36,41),(0x45de786d036f93717f86,36,51),(0x85469b6619573ed8ef42,37,42),(0x3a006090fe6926bd50b,37,43),(0x4e3d06a2d0f3de16cf33,37,51),(0x2c038bd7bb7c07edf6d,39,40),(0x181535705bcb294ec37,40,47),(0x4732a3352286ac69f7,43,44),(0x86ebe35e78181d9a459,43,47),(0x47e646585060ec5ce8e6,46,48)]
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
theorem conclusion : AffineWireTree.Solves t26 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N26

namespace W113Vega13.C09.N28
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t28.length := ⟨by decide +kernel⟩
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1905c2c435e1bcff465ac2,0x110020001110,[.raw 2 0x35fff57 29 0x13302012b0a2a14251e24021b06190618061702150213021202112d19]⟩,⟨2,0x18c046aaa532b3e2db91b4,0x1010010000211,[.raw 2 0x1df7ff5 8 0x130020131020904]⟩,⟨2,0x8bf7b3ded173d2e2bf2a,0x101101111200,[.raw 2 0x375d57f 8 0x131020904013002]⟩,⟨2,0x5e8c2244bd4bea428b600,0x100102111100,[.raw 2 0x37df55f 6 0x13102012f02]⟩,⟨2,0x9f48fa445afe5d2995ea,0x111021000011,[.raw 2 0x357dff5 21 0x1320232313230012c012832240a191e180a106411]⟩,⟨2,0x3063a6e3c98b822845c86,0x110101020011,[.raw 2 0x35ddff5 42 0x7d3319307d2f012c052b012901fa243c200a1f3c1d3c1302ac17062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x2701a6e5a1e32f8ff638a,0x100101211100,[.raw 2 0x37ddd5f 8 0x13102012f022204]⟩,⟨2,0x5d37baa161c386ce6f566,0x110121000011,[.raw 2 0x35ddff5 21 0x132022404062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x50a70c79c7479706025c4,0x1001010121100,[.raw 2 0x1f7775f 42 0x62c012602ac230a1a78183c0e02c50d7d3319307d2f012c052b012901fa243c200a1f3c1d3c1302ac17]⟩,⟨2,0x2cd7baf34cc3d90e2cca4,0x1001121110001,[.raw 2 0x1f5d5fd 29 0x12b0a2a14251e24021b06190618061702150213021202112d19013302]⟩,⟨2,0x5996153de7ca7a7af7140,0x1011012000011,[.raw 2 0x1d77ff5 6 0x12f02013102]⟩,⟨2,0x145b9a310a4295030e1da,0x1011010200011,[.raw 2 0x1d77ff5 8 0x12f022204013102]⟩]
def pts : List (ProductTerm t28.length) := [(0xc436a06f32f8db8d21ef4,14,18),(0x33f4a2c84be138a2fbc5c,14,19),(0x358c9662cb6ac228e16f32,14,51),(0xe5a2d92a955d85da03144,15,34),(0x65cbf06306a0b4e6d77b8,16,19),(0x5e4ec5d1d251c76337026,16,46),(0x3c1d7ba3bd7ea4460b43c6,16,51),(0x9499fe329c8b08e9c4210,17,19),(0xf6ac6d1a25db929e8874,17,25),(0x1148db28992e5f34259b8,17,44),(0x210190ccdbdfbea23f6488,17,49),(0xec5d3e21f98af015ccaea,17,51),(0x1d38c4af39deaa300b434,18,22),(0x3679c5be8ab8ec71a04d0,18,31),(0x4ad1225fa0a4c80a344a8,18,32),(0x1159dbde5d8436c305d9a,18,38),(0x1803ca2e9bf3fafc382ce,18,40),(0x1446c233a069af28df7ec,18,44),(0x20a9a03ae8a68f7d512548,18,48),(0x6b79ffeb98a9f6fad84,19,19),(0x7879179ccc7bc00d2dda0,19,21),(0x1a04d188520b3c95804ec,19,25),(0x1a704b883da3e68c7b270,19,32),(0x6c4b924b8e8d870b41318,19,33),(0x19a988ce1ed4477b864c6,19,41),(0xa8800fc9b7a990d13738c,19,48),(0x9392401c4ba17787633d0,20,23),(0x116838cad30fe34a3a3684,20,24),(0xe665437cc4da1cc98cc58,20,25),(0xdf7c791e16adbd57feba,20,43),(0xd3cc3afb9209fb8a2a3c,21,23),(0x6337fa8bc83dad35807b4,21,25),(0x1cd82465b9c5c3fc89a4e0,21,39),(0xdeb90b5dabfc299ad78bc,22,34),(0x2c7b9d81a88bfa608c27a0,22,46),(0x71768333e43cd30cc46b8,22,51),(0x2c394d8448924f26067318,23,36),(0x2093f9e8fbc70d03f948f8,23,47),(0x85f29509b38d0378e42f4,23,48),(0x59d00c41e2928cfc8ef00,24,25),(0x1144e6a78d96eeca2170e,24,44),(0xfca81d49e196edc9032a0,25,42),(0xd51bbb15759ec982de950,25,48),(0x4ef0772addc935bb6db90,26,48),(0x7cbcba24022cf33a4c24c,27,32),(0x218c8f078e9d0087967092,27,48),(0xc5427f1790be9e9e0b60a,28,51),(0x955e5a6fa780015a543f8,29,29),(0x1159db08146fafb1ec6228,29,30),(0x12e700099793a405ad19c,29,32),(0x471caa02d775a7849908,29,41),(0xcf1a7697688436fe70278,29,50),(0xa40c8932b8d9b97e57eea,29,51),(0x301616198285d90c1dc3c,31,32),(0xffe6bd378467f05adf1b6,31,47),(0x2671c340e22283b91d4c72,31,48),(0x398ab158d396ff7b38c440,32,39),(0x5a22a4c42b1273c73941e,32,50),(0x5e2c69f6f08a31a971458,32,51),(0x2157b69f9090d4e59a5d1c,33,34),(0x3feab90436d362846c57e,34,43),(0x166dabd49aa4da04e0282,34,44),(0x6398777b37c6dcbfcbad2,35,43),(0x1619d68d3faa15d5dfa26,35,44),(0x7c387e299c564d1b68e86,36,43),(0x47e1ee7f5e2330e1eedd8,37,44),(0x13461ecf8b15816e08651,38,39),(0x53549887de663fdfaa3a3,38,42),(0xd0a95310be615a4968dc,38,49),(0x40aec937935933c59e504,39,40),(0x8d1c32cd0346228462e,39,41),(0x1289efc9c49763dc6bb29,40,42),(0x22ea4785f498b02a5992e,41,42),(0x87daa8c055e73c5ed221,43,44),(0x8b27f4c3cd260ba6ff364,43,47),(0x2c0d719f4f70dccb4c8b7,43,48),(0x1bd99eea8ee234cccffcb,44,46),(0x54d691c242b7e3126345b,44,49),(0x49107cea4d07ad7313034,44,50),(0x1634f8ecedb7e06e006ed,44,51)]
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
theorem conclusion : AffineWireTree.Solves t28 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N28

namespace W113Vega13.C09.N29
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t29.length := ⟨by decide +kernel⟩
def p : Fin 8 → CachedRows.Data := ![⟨2,0xce6df4758dcdab37c,0x1010010000211,[.raw 2 0x1df7ff5 8 0x130020131020904]⟩,⟨2,0x1484eecd5686bda060,0x110010001112,[.raw 2 0x35f7f57 8 0x12e020304013302]⟩,⟨2,0x1f936f6460371d100,0x1011010000211,[.raw 2 0x1d77ff5 6 0x12d02013102]⟩,⟨2,0x1889353583cf1e1cc,0x111021000011,[.raw 2 0x357dff5 21 0x1320232313230012c012832240a191e180a106411]⟩,⟨2,0x89e3ec37bf94928ac,0x110101020011,[.raw 2 0x35ddff5 40 0x19307d2f7d2e062c012901fa243c200a1f3c1d3c1302ac15062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x13f33b25dea4ca6ddc,0x1001101111002,[.raw 2 0x1f5d57f 8 0x133020304012e02]⟩,⟨2,0x89942dc6cefd4d5ec,0x1000120111100,[.raw 2 0x1fdf55f 21 0x32313230012c012832240a191e180a106411013202]⟩,⟨2,0xc1fe4b5a921395f04,0x1011012000011,[.raw 2 0x1d77ff5 6 0x12f02013102]⟩]
def pts : List (ProductTerm t29.length) := [(0x3126312fef9618a108,1,16),(0x5f5e078588dd10f120,1,17),(0x838b17bc1e4a669fea,1,46),(0x116ffd960e893fb90,3,16),(0xcb1eb5c6a04bc76c,15,44),(0xc5bb1a8c404805428,16,18),(0xa1a568b3bca634320,16,22),(0x3311cf7ecae6a6288,16,44),(0x2aab7c5bf54786dae,16,46),(0x795d48abe860ad4d0,17,17),(0x63bbc73275dce45c8,17,35),(0x48bf9f0ddba17b1b28,17,46),(0x422da06579e6fcc7b0,18,34),(0x1485ab7a8ecd7bc9f8,18,35),(0x29ef267b72265dbcec,18,37),(0x222d8e3cf4edc964a,18,44),(0x275644e0042cc59f40,18,47),(0x2db1ba4f3ef9e069d0,18,48),(0x4354d8b265a9e8dc8,19,29),(0x2669aae7bd56acfe00,19,34),(0x4b87ab6a9371278bc8,19,35),(0x95d2e85e62a7c5404,19,37),(0x94a08bd49d711857a,19,46),(0x8e98f2df9fa41a548,19,48),(0x564e060287dae5a88,20,24),(0x122ec510fb679ce978,20,25),(0x645c7bc55889707e0,20,36),(0x45c949dbdd0a8176,20,44),(0x4ef855649f698366c,20,46),(0x38f70ae22ad6f5490c,20,48),(0xdc5edea11cd376d94,20,49),(0x2d83545af9786ceb0,21,44),(0x12a183a00c192a60,22,44),(0x12a2fdabf0c338bc70,22,46),(0x7103e59e06e5599c,23,44),(0xd072ffbd197f3c390,24,25),(0xc59ec93a8ff06cb18,24,39),(0x405280383477dc70,24,44),(0x23e4047f1cb6f2ae0,24,48),(0x22b9e94c5e9599b64,24,51),(0x3bedf68c27764ee68,25,25),(0x104fa142302c1f1298,25,29),(0x1397783111ef137c84,25,47),(0x2f280a637534244ff0,25,48),(0x1ad38030f6983ac8ec,25,51),(0xd4ab3a73568882430,27,35),(0x749fa737dcf5d75e,28,44),(0x10c60f64940f58b1f8,29,29),(0xcbf407a8286e8ab18,29,30),(0x2e2b4a94afa1019030,29,35),(0x474c11719f7cea5b78,29,36),(0x8bcd60e5636d1019c,29,46),(0x1e82bd7f5bd47efc1c,29,49),(0xda6a51c7b5e9e99b4,30,42),(0x101e982ca11435f0,30,44),(0x1d345d185a6ac587c,31,44),(0x35f597ec0a829eca0,31,47),(0x35850407ebc7d6b068,32,39),(0x2cc3ec42d739b6,32,44),(0x22bffb21ac17aedcfc,32,46),(0x3d0a96b1873a2f7b4,34,40),(0x22c6ce8981d30d5624,34,47),(0x11b9af8b1cf76a4b30,34,48),(0x4348f83af33f5469c8,34,51),(0x6e68800abbb6d7271e,35,46),(0x2557eacbf768b0525a,35,50),(0x84eb048816155169e0,36,36),(0x383dd306db55c5a064,36,39),(0x521bb84870b8e98634,36,47),(0x5a566d146f9fbb0648,36,48),(0xe3166128e5c0bbd490,36,51),(0x3f59c3fe89080e92cc,37,39),(0x44bdcc85e32961b91a,37,42),(0x1e3d4dc6b0f723b4e2,37,51),(0x3dbd85777bc28a8c3a,39,39),(0x1d6682ee79af60d1a,39,40),(0x11bb25a237b19a50e2,39,48),(0x3dd190da06b884d305,42,50),(0x65373540b79eefc9,43,44),(0x318fad081445d8336,43,47),(0x5f17494ff88676b1df,46,47),(0x15fd3552286191eb5a4,46,48),(0x1fc299b22f19a1e84a,47,50),(0x9bee52ecda117c1699,48,50)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 1
def width : ℕ := 92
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
end W113Vega13.C09.N29

namespace W113Vega13.C09.N31
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t31
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t31.length := ⟨by decide +kernel⟩
def p : Fin 8 → CachedRows.Data := ![⟨2,0x7df36c1f4b082a1156,0x1210010000111,[.raw 2 0x1df7fd5 8 0x12e020c04013002]⟩,⟨2,0xe83e135651215120a4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12d02013002]⟩,⟨2,0x94fb68795ef8672162,0x102101111000,[.raw 2 0x37dd57f 6 0x13002012d02]⟩,⟨2,0x28d735b1cf576c8e1a,0x210010000111,[.raw 2 0x3df7fd5 8 0x12e020130020c04]⟩,⟨2,0xdc592639d6ab60c6e8,0x110020001110,[.raw 2 0x35fff57 29 0x13102012b0a2a14251e24021b06190618061702150213021202112d19]⟩,⟨2,0xf948fb9322ddff10,0x1201101111000,[.raw 2 0x1f5d57f 8 0x130020c04012e02]⟩,⟨2,0x424fa51a263069fbb6,0x100120111100,[.raw 2 0x37df55f 37 0x58a300a942e112c012b082609e224039023641e5a1902de185a125a110a0f08cc1b012f02]⟩,⟨2,0x7c822d60d2eaf8ec98,0x110101020011,[.raw 2 0x35ddff5 40 0x1962f01962e062c012902ac240a213c203c1d3c1302c513062c012602ac230a1a78183c0e02c50d]⟩]
def pts : List (ProductTerm t31.length) := [(0x543a99656c6877caca4,1,25),(0x49ac3dfdcbae2fcb144,1,32),(0x31d9ea4b9ae34f275d8,2,24),(0x36205a7b79d3f90e38,2,25),(0x1f4b79caf310e08a000,2,32),(0xd74afecd4463d1de91e,2,45),(0x5a9cbc2ded2e4776964,12,17),(0x16a135e49bc83d2ea68,12,19),(0x1d0660d30679a69f1c8,14,46),(0x1952d456cabcdd2b13c,14,49),(0x8356307e091cea006c,15,36),(0x18ae1731c9530c0a374,16,36),(0x38020870d3c1cac9708,16,46),(0x34b0d9ef9d622045a0,16,49),(0x2bbfd57f8f065a95d0,17,17),(0x8cc66bbcca201c7b34,17,25),(0x68245648e9955a26c,17,32),(0x99bc4da0d0cf6badc,17,46),(0x368770128e6b9732c7c,17,49),(0x6fed049c4936c958c4,18,18),(0x26f551280e14d6eac,18,40),(0x1260c649afc59a98ba,18,44),(0x2170e952a03c7c34c34,18,48),(0x163d54eba7b3fbf9ab6,18,49),(0x1712c7f482919670b8,19,29),(0xbe7a0256e041f80f8,19,32),(0x36afcadf72c7f13b44,19,37),(0x2a1a3a123a90f39ea44,21,36),(0xe811a6a6f293d4156,21,43),(0x17694fc1634336dcbcc,21,45),(0x161cac8591dee1c0d8,22,29),(0x179926b67662b6484dc,22,35),(0x1355ab143f1a89da39e,22,37),(0xe72691cfd27aaf3f4,22,44),(0x64245f91453c214742,22,46),(0x1f654bbe590fb0a06e8,22,47),(0xde6c09f61cf7fdf5f2,22,49),(0x658ad500d868c36890,23,36),(0xafef7cd4d7e6e5e4c,23,44),(0xbd0dbe54aa6428248,24,24),(0xb02bd50ecd7b22020a,24,42),(0x1a9fb36d101b58e396,24,44),(0xdc50951589d5b7534,25,42),(0x264bff4afeebcb6b89c,25,45),(0x3ca03f56ef769f2cab0,26,36),(0x7ab6e74a628ce9b02c,27,34),(0x15ef940901f40a97f70,27,35),(0x38e38f227354bfe87d8,28,34),(0x113df9fb327a66d5a,28,44),(0xc9e28fc633a3494ec,28,49),(0x21ed886adc85244320,29,29),(0xca13193cc39c21edf8,29,33),(0x11d986f814950252b78,29,46),(0xbca6a271914ae7d24c,29,48),(0x15168c0f82f7409585e,29,49),(0x4276e67a582f729308,31,34),(0x829c7cb4567ef72c98,31,35),(0x15bcc69de472f992f90,31,47),(0x132dd34bb0e6925d0,32,33),(0x217e5c5f4fd1edaa0c2,32,42),(0x9a3305e2b350a57d0,32,44),(0x84b4010f38989b3790,32,49),(0x3cb683e6733120b1540,33,36),(0xe042d31d59224377ce,33,49),(0x4485edd191579fa1bf0,34,39),(0x45970a4797e1e1eae0,35,43),(0x2414fc144a83ccc3da,35,44),(0x2b107cc08f3feff7350,35,45),(0x8ca9b272d8e17f38aa,36,38),(0x60c71708643b575774,36,40),(0x2a82f1c4bf0600bb2a,36,41),(0x75856bc216513a393ee,37,42),(0x1fc81a46740c5fd98,40,44),(0x27098325a859ec46b,41,42),(0x9f3297f1a6db4d854,42,43),(0x1a04b4baa51448b759,42,44),(0x3d3a39ea3081f1c27b,42,45),(0x31d22bd2631ad73863d,42,47),(0x4eee867c9b49ca1b8b,43,47),(0x27e1fa7cdfe91ed12,43,49),(0xb55c8b768d561e2213,44,46),(0x14124b74bee665bfbd,44,48),(0x17ba326b029c78e2dd4,46,49),(0xe8f0104e1689925a95,48,48)]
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
theorem conclusion : AffineWireTree.Solves t31 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N31

namespace W113Vega13.C09.N34
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t34
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t34.length := ⟨by decide +kernel⟩
def p : Fin 14 → CachedRows.Data := ![⟨2,0x4bf9faf0b829aa6768842,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12d02013002]⟩,⟨2,0x4fa770d5c65c1d1a487d2,0x210010000111,[.raw 2 0x3df7fd5 8 0x12e020130020c04]⟩,⟨2,0xcc8ede283bb8cfbc0f90,0x110020000111,[.raw 2 0x35fffd5 31 0x12e022d3001822f062c4b256e24221e041d1a193818221704131e11029819]⟩,⟨2,0xcf01f2cd8e6f57a2c38,0x1011021000011,[.raw 2 0x1d7dff5 38 0x12f02058a300a942e112c012b082809e224039023641e5a1902de180a1201aa110a0f08cc1b]⟩,⟨2,0x597877d7bde22162f1af0,0x110010001112,[.raw 2 0x35f7f57 8 0x12e020304013102]⟩,⟨2,0x13074f2f1843522e29b48,0x1011011000021,[.raw 2 0x1d75ffd 10 0x12f0201330130012e06]⟩,⟨2,0x29ec7496e19c6c7bfe092,0x111021000011,[.raw 2 0x357dff5 38 0x130012f012e060e2c012b0ac624058a230a1f0a190298180a150a110a100a0f01820e05d519]⟩,⟨2,0x2dd2e00967c752193acee,0x1010010200111,[.raw 2 0x1df7fd5 10 0x12d0224022306013002]⟩,⟨2,0x1dfa651baa6fb4fd67880,0x1001121111000,[.raw 2 0x1f5d57f 31 0x2d3001822f062c4b256e24221e041d1a193818221704131e11029819012e02]⟩,⟨2,0x13528589f2fcc4c0109a2,0x110101020011,[.raw 2 0x35ddff5 40 0x1962f01962e062c012902ac240a213c203c1d3c1302c513062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x115b2952792d27a782188,0x101101211000,[.raw 2 0x375dd7f 10 0x13002012d0224022306]⟩,⟨2,0x1df12247f68282ceaaae4,0x1000120111100,[.raw 2 0x1fdf55f 38 0xe2c012b0ac624058a230a1f0a190298180a150a110a100a0f01820e05d5190130012f012e06]⟩,⟨2,0x617762f4d3f07d58e2cc8,0x100100111120,[.raw 2 0x37df55f 10 0x1330130012e06012f02]⟩,⟨2,0x1518d625c77e63b05d010,0x111001020011,[.raw 2 0x357dff5 57 0x42c01c3230220011e511d011c021a01160113290e020d01cd170e2c012b0ac624058a230a1f0a190298180a150a110a100a0f01820e05d519]⟩]
def pts : List (ProductTerm t34.length) := [(0xbd87b5cf0250c4e20374,13,46),(0x7a2eadb1c0450dbd9a776,14,46),(0x37d0c065ae35bad919fe,15,44),(0x3602e4a5718043f8117ec,16,17),(0x5edec796595ca7a96866c,16,22),(0x393058a90488f8821338,16,24),(0xb20fac6bad0326249842,16,43),(0x29f623fecbfbf760555c,16,44),(0xb6a4a80897e4175f3713c,16,46),(0x174f23661e0ac0e5f1f43c,16,50),(0x43a0b5bfb333ff9d9fafa,16,51),(0x2c3c5ae1665b223d222c,17,17),(0xc11a1744c8803a0608be,17,44),(0x202d5e19b97e70be36926,17,51),(0x3a6c3c8a6ea6c48a8da0,18,44),(0x11de12aafff8a6f38a414e,18,48),(0xda32264874da63055374,19,29),(0x11b15f4a74dde8ef46e01e,19,51),(0x1b769f5072f37775b41c0,20,25),(0x13a8947ba8b49c76f8b9c,20,30),(0x695b0414efa3f3e1fde8,20,32),(0xccc12ccdce6ac3feeb1ac,20,35),(0x10a11dfadf0d10c86da044,20,36),(0xd7958d703b16661f89dd6,20,46),(0x99d0ec83e89e68ffb6ac4,21,46),(0x464ba0902f373325ab1ae,21,47),(0x5fbacd6d0ffaf40b9e6b0,22,35),(0x6f5c86cfd587b4af9054,22,44),(0x6f8761cacb8fc9811021a,22,46),(0x31c4eab1831f4bff7dda4,22,47),(0x4cb1addfea652fd389380,23,34),(0x32465992e7220143721e8,24,24),(0x591a9ee71453cba004150,24,36),(0x149383da89818765134f0e,24,39),(0x5f6186d4425bf85daaae,24,44),(0x2e05f0b6bc7147bebde2,24,51),(0x5202a227270c12382ec48,25,29),(0x4ddc4108c5c2c89a63678,25,39),(0xf6cab7216be09d1124d70,28,36),(0xccd836144a8df0f24f0,28,44),(0x445a2165e591e6154abe4,29,32),(0x1552e6a9fd6d4a751bc7e,29,48),(0x6d4bc7f4d1a33980d6804,29,50),(0x2ddafe0f0bfb8e13fab68,30,32),(0x19c2ba0595caf1db22a0,30,50),(0x2d9c5cf3289c55e5f527a,30,51),(0x5f731a933e62eeb648c8,31,44),(0x80f4f8aea6cb265db78,32,32),(0xb7fdae83d8b0f04a29a2a,32,39),(0x48490f043e7e80752a5f6,32,42),(0x354541fbe61ed99b8dae,32,44),(0x3d9992e6e60a474798006,32,48),(0x177b039b272d66b764d158,33,46),(0x58609ad972434bc05502,34,40),(0x11112cb9756e32abb216e,34,41),(0x6641f90a7b53c4dd6998e,34,43),(0xc482c67582447af2b79a,35,40),(0x18cffbad92a039a061258,35,43),(0x19cf441773d4e1fe42df2,36,40),(0x17282750415335ee882ba,36,41),(0x67a81c13e0eedf9f7a0c4,36,43),(0x23703c17772299fba175,37,43),(0x9d1bd7eb124a43f2c49f5,37,50),(0x47310cc4fa2c6558c4e9,38,46),(0x1fe1026c672e41876b201,38,51),(0x13a9b82792df3663e06354,39,39),(0x471f55815e4bb5d0c4c8,39,43),(0xaa35db76b3a0b20114c5,40,46),(0x188b4d8e80357706d6b985,42,47),(0x253af526e1ce28a1f55c,43,44),(0x3c64d1d7e1a568455bda9,43,47),(0x1b7ab761508112d2c4701,43,48),(0x4d6c4d1d88178284330,44,44),(0x1a4052057fd7a72d59726,44,46),(0x1402e1129d147678a9b5a,44,50),(0x6073d7ed4496c77bad63f,46,51),(0x1ddf7fc91a45701f0844b,47,50),(0x561c5de18d458b2699620,51,51)]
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
theorem conclusion : AffineWireTree.Solves t34 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N34

namespace W113Vega13.C09.N35
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t35.length := ⟨by decide +kernel⟩
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1028decc5eaef8bdfbcc8,0x210010000111,[.raw 2 0x3df7fd5 8 0x12e020130020c04]⟩,⟨2,0x8d4ff1532381320ba308,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12d02013002]⟩,⟨2,0x11ae125d2bd58f8047e38,0x110010001112,[.raw 2 0x35f7f57 8 0x12e020304013102]⟩,⟨2,0x91ec8c3b489a7c291620,0x102101111000,[.raw 2 0x37dd57f 6 0x13002012d02]⟩,⟨2,0xa944a812c5fdca9c5928,0x110101020011,[.raw 2 0x35ddff5 40 0x1962f01962e062c012902ac240a213c203c1d3c1302c513062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x223db93c3489cd7229b0,0x111021000011,[.raw 2 0x357dff5 38 0x130012f012e060e2c012b0ac624058a230a1f0a190298180a150a110a100a0f01820e05d519]⟩,⟨2,0x1ac2edf665f3c50c5d38,0x1010010200111,[.raw 2 0x1df7fd5 10 0x12d0224022306013002]⟩,⟨2,0x12142425a8a539088f170,0x120100111100,[.raw 2 0x37df55f 27 0xa330a2e0f2d012c1e2432220c20041d0214081102102817012f02]⟩,⟨2,0x1f798ed973701b9e8e78,0x100120111100,[.raw 2 0x37df55f 29 0xf332830412e012c012b46241423081e061916180c1108104619012f02]⟩,⟨2,0xcf727344b34f666a1e0,0x1201101111000,[.raw 2 0x1f5d57f 8 0x130020c04012e02]⟩,⟨2,0xbfd0d6b4d7534e7cf48,0x1001121111000,[.raw 2 0x1f5d57f 31 0x2d3001822f062c4b256e24221e041d1a193818221704131e11029819012e02]⟩,⟨2,0x18d27741796113071b60,0x111001020011,[.raw 2 0x357dff5 57 0x42c01c3230220011e511d011c021a01160113290e020d01cd170e2c012b0ac624058a230a1f0a190298180a150a110a100a0f01820e05d519]⟩,⟨2,0x7dc14a3c91d4b908fb48,0x1000120111100,[.raw 2 0x1fdf55f 38 0xe2c012b0ac624058a230a1f0a190298180a150a110a100a0f01820e05d5190130012f012e06]⟩,⟨2,0x3b59e3889e04a55db1e8,0x101101211000,[.raw 2 0x375dd7f 10 0x13002012d0224022306]⟩,⟨2,0x61e6451305adb629a68,0x1021011000011,[.raw 2 0x1f75ff5 27 0x12f020a330a2e0f2d012c1e2432220c20041d0214081102102817]⟩,⟨2,0x33f1f7ac23ce73f6bec0,0x1011021000011,[.raw 2 0x1d7dff5 29 0x12f020f332830412e012c012b46241423081e061916180c1108104619]⟩]
def pts : List (ProductTerm t35.length) := [(0xd80a41633b96dbb02db0,1,32),(0x20f2737ce565e60c55a,13,44),(0x2a82a06f90c0c2fb783f8,14,46),(0x1b2ed8c61e7e54305e32,15,44),(0x169eccce8c0f37ee8f180,16,17),(0xe2e47c6f648f9274e4d0,16,20),(0x46fbe2abed50a98832a00,16,34),(0x1e17a2507117d05e4b08,16,43),(0x3fd4dc1b1fe32ab3770,16,46),(0x66c127c9cab1a091f09e8,16,50),(0xc1c2f4bab69b00fe1330,17,17),(0x14e3e8ad973c55693608,17,32),(0x11be3f790edf755f8f67,17,44),(0x68943fc419e62c7c5c68,17,46),(0x3e6ffe5830b88f50e456,18,44),(0x16251130c1f275af9aa28,18,48),(0x1a1a560888d8996266b8,18,51),(0xd13145d055f5c19b3770,19,19),(0x9a0346edeacfdd3988b0,19,29),(0xa5fc05894a0ac8de6180,19,32),(0x642a79ccf3a5685fda30,19,35),(0x5463d35b83252b0c6ab,19,44),(0x13d01bf84cd052f528750,20,25),(0x45bbb022f024701aec18,20,32),(0x399ab45cf23359f7a26a0,20,35),(0x9c55492b7e1629df13c0,20,36),(0x928888fc72c538ec65b0,20,46),(0xcb844263b71f4210bee0,20,51),(0x16957cd7e279bfbf2ac70,21,46),(0x9a2b8617a684b2d93758,22,51),(0x924e87a7e4e037706900,23,51),(0x2b281af3cebdfd6bf800,24,24),(0x3530a9b10283401c8c30,24,36),(0x2c405374a736c2a972528,24,39),(0x10cbd1f79346574b6fa0,25,29),(0x1cb603cb8b4756903c950,26,36),(0x7567aa6382c3fdda762,26,44),(0x808b5e51119814892ca8,26,46),(0xe234c85c73a1ccb4763,27,44),(0x14c087e54e6e74f15270,28,36),(0x2cd8981d9966378d09f,28,44),(0xa6043f2a7373a78a938,28,48),(0xbfb30193155289ee2e58,29,32),(0x6cc1775c1c18c655d0,29,35),(0x6fa1a75f6ce084b0bc30,29,47),(0x1101a6cbea686a784d188,29,50),(0x869f03d181dfa90d347,30,44),(0x1089e98035329488060d0,30,46),(0xf7b1174021ad53ad6a88,30,50),(0x2666db92c7e5aec243bc4,32,39),(0xbdaa9420ccd231430934,32,48),(0x9932f5804c5a3487ac54,32,50),(0x175e56c0a0951b609977,33,44),(0x15b05df391029bef43400,33,46),(0x248b426399c7a14351e0,34,40),(0x1269e0f9e21aac17a1d8,34,41),(0xe9c8089cbd9e6d237758,34,43),(0x99ec5aaebcdb3822f258,35,43),(0x7e9e275d81cb0daf4c08,36,38),(0x937966e17ffb531b2d98,36,41),(0x11a76e6378c9f3232e138,36,43),(0x16c011d05eb14eaf3900,38,46),(0x36f1ec291b698a6939ce0,39,39),(0x147436b014ab7bbf813c,39,41),(0x1b15659b7006e9a17228,39,43),(0x565035e79d7bfad7f00,41,50),(0xf3cdb76b8d3a51dbb1,43,44),(0x6a73eede134773a4030c,43,47),(0x5da77040c2ff9c4e8b70,43,48),(0x167473b50edd95f434a,44,44),(0x9fd801e225145a4bbb27,44,46),(0x6e9c3285426c72124f74,45,47),(0x29a4fc32bc68450aa9440,47,47),(0x5b6209c261cb0972c8bb8,47,50),(0x1526dbc47d96350f61a4c,49,51),(0x487a8737c2555eb7e6078,50,51)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t35 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N35

namespace W113Vega13.C09.N36
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t36.length := ⟨by decide +kernel⟩
def p : Fin 14 → CachedRows.Data := ![⟨2,0xf9fb4e34310fe2318fd0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12d02013002]⟩,⟨2,0x2778ceb243bac01676f48,0x1210010000111,[.raw 2 0x1df7fd5 8 0x12e020c04013002]⟩,⟨2,0x191c5f7ab3224c11e1cc,0x101101211000,[.raw 2 0x375dd7f 10 0x13002012d0224022306]⟩,⟨2,0xf333baf0337b6a37436c,0x1001101110002,[.raw 2 0x1f5d5ff 8 0x13102012e020304]⟩,⟨2,0x2e22785bad7383f7e9514,0x1201101111000,[.raw 2 0x1f5d57f 8 0x130020c04012e02]⟩,⟨2,0x518f4e0b2843e7e1501a8,0x102101111000,[.raw 2 0x37dd57f 6 0x13002012d02]⟩,⟨2,0x3244e83e0c3730568fd38,0x210010000111,[.raw 2 0x3df7fd5 8 0x12e020130020c04]⟩,⟨2,0xd69ad13611611410d0c4,0x110010001112,[.raw 2 0x35f7f57 8 0x12e020304013102]⟩,⟨2,0x105be2e9ed9fb58c82a98,0x1010010200111,[.raw 2 0x1df7fd5 10 0x12d0224022306013002]⟩,⟨2,0x1062421868bbb52fa4814,0x100120111100,[.raw 2 0x37df55f 32 0x7d327d3002932e032c072b019624141f501e50181e123211141002c519012f02]⟩,⟨2,0x587d060ec2822b375ec4,0x1100120111000,[.raw 2 0x17df57f 27 0x23320a2e012c05251e24081f02130812021108100a0b2317012a02]⟩,⟨2,0xb50c80b9dcb09249fa54,0x1001010121100,[.raw 2 0x1f7775f 40 0x62c012602ac230a1a78183c0e02c50d01962f01962e062c012902ac240a213c203c1d3c1302c513]⟩,⟨2,0x33e409e9739b8bb32b06c,0x110101020011,[.raw 2 0x35ddff5 40 0x1962f01962e062c012902ac240a213c203c1d3c1302c513062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x382fe965e545a3513da00,0x1001020111000,[.raw 2 0x1f7f57f 31 0x132020304052b01fa240221041f321e361b021902150213040f320e028917]⟩]
def pts : List (ProductTerm t36.length) := [(0xbec8c465e4348d6fa8440,1,17),(0xe102bb5e40e5df284fc0,12,19),(0x32fb2c8648e13d92f2668,14,14),(0xaac608c6dda9a6804562,14,44),(0x18d40e7d9baef276f00c4,14,46),(0x22f94a87532c6c64aa3c8,15,36),(0x54415f52e53f46769cfd0,16,19),(0x41690bdccaf1116332028,16,22),(0x2202bf558deb41c12b9e8,16,33),(0x21d457f20031ee0ec1c0,16,43),(0xfe77f6a809fad2ec2e16,16,44),(0x44a8c1311dfdd4ecaa23c,16,46),(0x4d6988356c7dd6555c208,17,17),(0x4578636a1ec608d3dda8,17,25),(0x60d5323fbfc9d17f2b8e,17,44),(0xe8a61caa2644a91164764,17,50),(0x20b157c2c20886da011b8,18,18),(0x141692cba0196e56c47000,18,34),(0x935c51390bdf8e179a5a0,18,35),(0x7a203a5994f7b07ef6a6,18,44),(0x104fbdf499473d933bcb8,19,19),(0xfafb658f450601f55450,19,29),(0x104fbdf499473d933bcb8,19,32),(0x2a03a8c8e57f0a9b7f22,19,44),(0x5881d017fd77a597d73ec,19,47),(0x54415f52e53f46769cfd0,20,32),(0x269ecdbcfd87ffea6be288,20,35),(0x76a74c985ae2da20d70b0,20,36),(0x5be6be6ac86cc17e5e78c,20,39),(0x416eb653a858b8ed8474,20,43),(0x14b8c066813bc237f8930,21,29),(0xcfd9092befbe4687f80e8,21,45),(0x188aaa41e059751283e,22,44),(0x7cac63d94a64598d1114c,22,47),(0xc8653816910c013b33ae4,22,50),(0xa2e86b9d692cab1f18368,24,36),(0x8ea1036c0dc2671fe3620,24,50),(0x30bf7c5694497e4aa6e0,25,29),(0x7bcc9e6c5da285b33778,25,42),(0x6fe09e17e0be5918520f0,25,45),(0x120a463e80c0feedbf1778,26,36),(0x32d3bea96a3a4dae35e8,26,44),(0x88ba4d9dccaa9d4143b0,26,50),(0x370fc33cc65d5800411a0,27,32),(0xba320a9c03457038fe40,28,29),(0x773e37f7fa81dc895b28,28,34),(0x119e12eff6aabb80769f0,28,36),(0x62832904ae1e1318522a,28,44),(0x422e286bdc9e979ca9ed0,28,48),(0x255cfb0af61afc56a9538,29,29),(0x98ab6c2c1c92164bd498,29,30),(0xa8d455530bd4600ef88f8,29,35),(0x19997dcd315da19e08b70,29,39),(0x260fd453ca0dc87244a0,29,44),(0x83c485bb6edc9cc9444cc,29,49),(0x9970077c916b29f0adf8,30,31),(0xd8538c5a6ff27a23f218,31,31),(0x36f67826aaace46ed2908,31,36),(0x652bb33c2295b20563a48,31,46),(0x13fd3cabab239aa53d1c8,32,33),(0x11e1724f205d831f24ef8,33,36),(0xf7c7a84f8bcf99aa792,33,44),(0x7793a261e035a9ee8c88,34,40),(0x504b6d9af830c023abe2c,35,43),(0x1204f2ff91f3d404ef30,36,38),(0x2ee6e54555aa41f4c3d7c,36,40),(0x4fc9e06ccff8c5b5afb4,38,46),(0x1da885a156a8af88527a,39,43),(0x257db8e36979b76e8eb0,40,46),(0x8634ff8b85614900e8a,40,48),(0x52f00b30eb8411632054a,42,47),(0x19467bfe2472badc13c36c,42,50),(0x193dfd587335f0b4ce2d,43,44),(0x14f16d76a5e4740a0c010,43,47),(0x566ef95c1b6fc132ba9c,43,48),(0x784fef5c92aa3eaddf88,43,50),(0x7092cc0cc3583647d2c,44,44),(0x132d9ebd06850dd34b0ab,44,46)]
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
theorem conclusion : AffineWireTree.Solves t36 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N36

namespace W113Vega13.C09.N43
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t43.length := ⟨by decide +kernel⟩
def p : Fin 7 → CachedRows.Data := ![⟨2,0x1462bef23c3cb93de,0x1100102111000,[.raw 2 0x17df57f 6 0x13302012a02]⟩,⟨2,0x2d546a6d7fc9778ec,0x1100100111200,[.raw 2 0x17df57f 8 0x132020c04012a02]⟩,⟨2,0xe99779e9323ca58e,0x2100101111000,[.raw 2 0x37dd57f 6 0x13302012d02]⟩,⟨2,0x226be6b04652b9010,0x110010002111,[.raw 2 0x35f7fd5 6 0x13002012e02]⟩,⟨2,0x4562020b50fd2dd4,0x110010001102,[.raw 2 0x35f7f5f 21 0x13102052f052e052a0a24021d0219021604130f11]⟩,⟨2,0xc5f8da99e7514332,0x1000110121100,[.raw 2 0x1fd775f 49 0x1931372f012c6424021f0a1e161920180c0f0a0e018715042c01c3230220011e511d011c021a01160113290e020d01cd17]⟩,⟨2,0x3e6f85deceff79b4,0x110101020011,[.raw 2 0x35ddff5 42 0x1933082c022b05ee2402de230a1e01aa1d0a150a10500e03a915062c012602ac230a1a78183c0e02c50d]⟩]
def pts : List (ProductTerm t43.length) := [(0x4c17cb64a18c8658,13,44),(0x266d713ddad48bb0e,14,51),(0xb672cecb4940472,15,44),(0x121b5f4ee4e899e8c,16,29),(0xb0749fea039dfe858,16,35),(0x7ebc05265b36e8ce,16,44),(0xb4d4f543ec37bc926,16,45),(0x4291461cc853d3782,16,51),(0x8bec1113d5ef78c,17,44),(0x3a13566dc02edfe8,18,25),(0xe93b2a07ac4a2f60,18,29),(0x3660c21a1eee0b60,18,44),(0x255d26abb5f84db04,18,52),(0x1e56038f7c4799dd4,19,29),(0x9976a150a97b05f38,19,35),(0x28d2fddb30e066298,19,36),(0x29db7a9478e3d118,19,44),(0xa58aeea93743adf0,20,25),(0x5c626888d0e9fa694,20,34),(0xa9d11bebb19e66a8,20,49),(0x28c679d4e31565244,21,34),(0x57bc58a27a7f855a8,22,36),(0x2eff981a08a6168c,22,44),(0x38a4589b183cf47c,23,25),(0x164a990ae25c1b498,23,34),(0xf47ce8b869f3ebbc,24,25),(0x8f5d1e6a14275c188,25,36),(0x613051da53524336,25,39),(0x404c983efa698de7e,25,46),(0x2e9a5ac20cf031726,25,49),(0xe417afb13647296,25,52),(0x28991f3b17702431c,26,36),(0x4e11ef7531e554250,27,52),(0x2270a3462cc663b04,28,34),(0x27b7a95159911120,28,36),(0xf091f7348d1e49ca,28,52),(0xdbaf7f9dea709994,29,29),(0x4214820930afda54,29,37),(0x21224cc073e53a9e,29,40),(0x137d51666f2a65d6a,29,49),(0xe13a359e1bdb713e,29,51),(0x233737fdcb118d628,29,52),(0xc9d5c6c7ffd91dae4,30,36),(0x1068fd1bacf3e7450,30,52),(0x85af056ef0798ea18,31,34),(0xad75051c4a78f292,31,37),(0x1c512c382710f6c26,31,49),(0x2395153ce15b6533c,31,52),(0x1a4175e741cb31f54,32,36),(0xab7a243ea0ce170,32,44),(0x190da8868d1031c66,32,51),(0x6860fe1664aa832a6,34,39),(0x7bf790c796e5f26,34,40),(0x7abbc2557826f90,34,41),(0x12c56bcfba121e124,34,43),(0x1aaf42a6babc0fe4,35,37),(0x22fe6da8db4302d4,35,40),(0x4ac18149a9868ad2,35,41),(0x37ea4a5172e1714,35,44),(0x1cde3c4b37e4821f06,35,45),(0x6b8b3c3fdcc8eee5e,35,46),(0x278ef423aeb7fb958,35,51),(0x7234ef320941bf5a,36,41),(0x7653a2388d4b4498,36,43),(0x59a6b4c413a3dd6eb,37,39),(0x2bb387b1160f2ccdf,37,42),(0x12a51fc905fd3642c0,37,46),(0xe101a5863d3ca0adb,37,47),(0x28167f40454252db6,37,50),(0x607c26606d6e81c1,38,46),(0x6573749496647d23f,39,46),(0x4a9091367b19e8b7,40,49),(0x4e6535e3290def193,42,46),(0x6a7c54faaefef6a16,42,52),(0x190c88f1385d5d7,43,44),(0x21429065a481a47c,43,51),(0x1adf4eaf38dae66,44,44),(0xd33f47081d5bfe30,44,47),(0x42dd98a05c32e18b,44,51),(0x8068850aec6f96e8b,46,49),(0x120af2c0b96dda4ad4,46,50),(0x6b435af318305141f,47,47),(0x87b49736d4d6d2c6b,50,50),(0x1442bff713f15cc21e,50,52),(0x2ec9c0075a688e904,51,51)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 2
def width : ℕ := 90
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
end W113Vega13.C09.N43

namespace W113Vega13.C09.N44
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t44.length := ⟨by decide +kernel⟩
def p : Fin 17 → CachedRows.Data := ![⟨2,0x397a77feca8bf3a46cece2,0x1100102111000,[.raw 2 0x17df57f 6 0x13302012a02]⟩,⟨2,0xd93fa021f7f3b3221a0e4,0x1001001210011,[.raw 2 0x1f7ddf5 15 0x13402010401320131012701250209]⟩,⟨2,0xef46a38cbafe1e79b2eb4,0x1101001210001,[.raw 2 0x177ddfd 8 0x134020b04012702]⟩,⟨2,0xfd312f77cfbc50a35e46a,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x1340219321930012c01293222141e0a1b0a140a106413]⟩,⟨2,0xec1327317dd1151c0d470a,0x1100100111200,[.raw 2 0x17df57f 8 0x132020c04012a02]⟩,⟨2,0x69c6c0f491442b57d30516,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020134020b04]⟩,⟨2,0x8ea100c0712b08740b8e48,0x1001001110002,[.raw 2 0x1f7d5ff 21 0x1340205310a300a24021f021d0218021402130f11]⟩,⟨2,0x3244872660806a754c5aa6,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x12e02013002]⟩,⟨2,0x5b5fc476101c5b4eb453c2,0x1001010121100,[.raw 2 0x1f7775f 42 0x62c012602ac230a1a78183c0e02c50d1933082c022b05ee2402de230a1e01aa1d0a150a10500e03a915]⟩,⟨2,0x3e658c41cdcd187f102256,0x111001020011,[.raw 2 0x357dff5 49 0x42c01c3230220011e511d011c021a01160113290e020d01cd171931372f012c6424021f0a1e161920180c0f0a0e018715]⟩,⟨2,0x31fc931720d6282e8466d0,0x2011010000111,[.raw 2 0x3d77fd5 6 0x12d02013302]⟩,⟨2,0x37ce843867df7ee781996,0x110110001112,[.raw 2 0x35d7f57 21 0x5310a300a24021f021d0218021402130f11013402]⟩,⟨2,0x9789e08dd887ae9c55a3a8,0x110110201100,[.raw 2 0x35d7f5f 15 0x13201310127012502090134020104]⟩,⟨2,0x416fc2eaa7b3b1adc00094,0x111011020011,[.raw 2 0x3575ff5 31 0x322c012b1929012609e223141e0a1d0a1c03fe1b141a02980d0aad17012f02]⟩,⟨2,0x54bbfccaf8c0f9e20cd370,0x110010001112,[.raw 2 0x35f7f57 19 0x130020a340a24011d011b0118011401120a0f]⟩,⟨2,0x2083b173a26a812242c59c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13002012e02]⟩,⟨2,0xbf8f78f501381d08f8c84,0x100100111200,[.raw 2 0x37df57f 25 0x13202052f1e2e1e2d012c1e2a3224021f0c15160e020d5a15]⟩]
def pts : List (ProductTerm t44.length) := [(0x1bae6341ff2c12c17068e0,9,40),(0x1f903be4eb08801cf0932,13,44),(0x2d5c24867536e8c4c36a8,13,49),(0x5b495d8827ed527960e184,14,16),(0x9a3390600c6cc46f7f9ca0,14,31),(0xd5cfaa4a563176860c85e,14,44),(0x90db1a2148dc252aa55e62,14,48),(0x28deb7d9122b7ae7dd4b12,14,49),(0x16646aa8051dd0ae5e15e4,15,44),(0x95ef96ac0222ec27b08f78,16,16),(0x6267f0c8b4a1204ecf1e38,16,29),(0xc91eeedaa4cd6c31da3ab0,16,32),(0x1edb9e1f8532f87d138b1c,16,43),(0x12052f53cf939f378d6eb2,16,44),(0x24b82ff5554e57b84935526,16,45),(0x1c97f354c7bb3dc1c8a644,16,47),(0x48aaf3317c5904c1d703a8,17,17),(0x48f9470ef5d8503df2dcd2,17,50),(0x23c1d81fec199db900e1c0,18,24),(0x3ec964e856e878ec71114c,18,29),(0xdba8da3aaefbe3a5026ac,18,44),(0x5b2b65217711dc26857c56,18,50),(0x63dc9e9fd1a7a886eb4d4,19,43),(0x35d64e05fde28718f3a324,19,47),(0x6583e661ca7cfb39dbefa4,20,25),(0x101c834312159ecc85635f0,20,30),(0x33451744c18933ec27ad0,20,38),(0x364061c01f5915f79b82a,20,39),(0xb397c6eaa09686dfa9fa2,20,40),(0xdb107da438d06688d5448,20,41),(0x3d2a1409c8efc4c93dd7ce,20,49),(0x3af55d2ec9e5b67e270178,21,37),(0x501220a5df63c2d61cfdcc,22,24),(0xbbbfcbff01703b2b50b878,22,36),(0x16e0130582402dd35f6ac2,22,37),(0x18a797ec35c5c951dd8e23c,22,45),(0x10b1e2f3c9f67e162f7dd30,23,35),(0x78d580ef43da73795a7462,23,42),(0x15beeb1a2f9cd38b9bf7e18,23,52),(0x380f53e3a83697a5c8b76c,24,24),(0x2c9cb215cd9e6e8c9451ae,24,50),(0xfd9612d7e13a27abbfd502,24,52),(0x28cb29cfe19e3e6b34f2a8,25,25),(0xd274339d3484e7e387da42,25,52),(0x1120ff6f1ff9c155059954,26,44),(0x2c4762fa5c39c0daef304c,27,27),(0x6218bf23b6d2079d3716b8,27,30),(0x2e83018029927e0cf8a150,28,29),(0x3f6e315b6f09f0e4f1b7dfc,28,36),(0xa42d223c086b937d92a0cc,29,29),(0x18c1b594aef4db3f0ddecc,29,30),(0x2e6fc1d2728e19f88e1be8,29,31),(0x2a4b6bcbdea04d6d171c4,29,40),(0x125315a1085cc0ddd156b8,30,37),(0x508b9e74772a15a0264346,30,42),(0xcaf688c96e3931aeeae2a,30,44),(0x396a7b32204a632f327dca,30,46),(0xc8f7bf797e93e9a524b12,31,44),(0x70e8cbe4974ec6dd17798,32,36),(0x5d45468b0e9e5091004f76,32,37),(0xa9353aa4d2a05f9589992,33,44),(0x11616eefbd0282c49c1761e,33,49),(0x2720ac54659bbd917defd24,35,36),(0x8c641485dee7752f9e2c,38,44),(0x147e8a3339d7ebc4ad54b4,38,49),(0x1274fe5f37c32b9641d98,40,44),(0x2a89de5faeb424ac743c29,40,49),(0x162a589cd35c08e92fddc,41,44),(0x3e0d8c12fa0020fc03924,41,45),(0x6f504c35cd26e0c90e4ae,41,47),(0x1b453f0c9f1b2ef185bae3,41,52),(0xa57b69bbf1f759da7053a,43,51),(0x14d7e44f6f378892c1d375e,47,50),(0x112c6dfbb5f1c6eee5d54c8,50,51)]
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
theorem conclusion : AffineWireTree.Solves t44 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N44

namespace W113Vega13.C09.N46
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t46.length := ⟨by decide +kernel⟩
def p : Fin 13 → CachedRows.Data := ![⟨2,0x7208d4e2b8c6af2a3350,0x1100100111200,[.raw 2 0x17df57f 8 0x132020c04012a02]⟩,⟨2,0x18b9bcc4c0f55ab23126,0x1002101111000,[.raw 2 0x1fdd57f 8 0x12e020133020b04]⟩,⟨2,0x1d047db04c8292415568,0x1102101111000,[.raw 2 0x17dd57f 8 0x12e020b04013302]⟩,⟨2,0x10d7dcaead0d4c6169b0,0x1100101111002,[.raw 2 0x17dd57f 32 0x172c022b119824089a2314200a1f14190a1503e0121e1001e60e099717013302]⟩,⟨2,0x378fc35356aad9d201aa,0x110010002111,[.raw 2 0x35f7fd5 6 0x13002012e02]⟩,⟨2,0x1bf5f688bc3cdcfc9458,0x110010001102,[.raw 2 0x35f7f5f 25 0x1310205330a2f0a2e0a24021f041d04190216021506131915]⟩,⟨2,0x2f7aa0f132b5463621c,0x100100111200,[.raw 2 0x37df57f 25 0x13202052f1e2e1e2d012c1e2a3224021f0c15160e020d5a15]⟩,⟨2,0x165e1ea33a91e4794e1a,0x1001201111000,[.raw 2 0x1f7d57f 10 0x12e0201330224020b06]⟩,⟨2,0x9d85b515ae4e0694caa,0x110210000111,[.raw 2 0x35f7fd5 10 0x1330224020b06012e02]⟩,⟨2,0x1f245ba9b196fabf118,0x10110001102,[.raw 2 0x3dd7f5f 34 0x1330131012e022408072c02de230420021e041a02160192130212480e040d02ed15]⟩,⟨2,0x153bf05227af3e6ad4a4,0x1000110121100,[.raw 2 0x1fd775f 49 0x1931372f012c6424021f0a1e161920180c0f0a0e018715042c01c3230220011e511d011c021a01160113290e020d01cd17]⟩,⟨2,0xc873ed20c5476fc424,0x110101020011,[.raw 2 0x35ddff5 32 0x12c78243c230221181d0a0e020d410f062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x5193fb791f15cc378ec,0x111011020011,[.raw 2 0x3575ff5 31 0x322c012b1929012609e223141e0a1d0a1c03fe1b141a02980d0aad17012f02]⟩]
def pts : List (ProductTerm t46.length) := [(0x7e5719c1150093e29290,12,16),(0x10eead08695b48b161ee,13,44),(0x10d1c4a1d70928563b68,16,19),(0x23130a7af69e958c5628,16,29),(0x8dec68b5028fe445dfd0,16,34),(0xaa9a0cf0dd4635346fc0,16,35),(0x5102aa9a772270d260c,16,43),(0xbc6a8cfe8f49cb6660a,16,44),(0x13206251fd4262a6040bc,16,45),(0x5e08cd69b1eb4d824118,16,47),(0x4219b2c9cd0cc045352c,17,37),(0x56b036ddb6666479c880,18,35),(0x11d15d30a1cbb79c7eb8,18,44),(0x7af164af828786fef748,19,29),(0x1397a2a35bdeca6a0f928,19,35),(0x7601e58e021a7b79864,19,44),(0x1af90a51cbba9165400,20,25),(0x1e569c53728d61bb2838,20,35),(0xf2696cee51df6b547fa0,21,34),(0x35040e8da0166530a944,21,37),(0x275af36a8646b9fddb60,22,34),(0x10b14440f90738df7e18,22,37),(0x7b80e19913c6268a940,22,44),(0xfccc402eeb0d685c2a8,22,49),(0x484e3b3be8a80980000,23,25),(0x89ebfd2f5d8dbc4414a8,23,34),(0x65026c05e8d91c58a680,23,36),(0xcb263724437c87faad4,23,51),(0xe8d09acb685c0a8c048,24,25),(0x1e619224124800694c50,24,36),(0x266d052312b1ff5d8e030,25,36),(0x4c176cbbaf349c27a2a2,25,46),(0x1d5fde76d86e6214ac00,25,49),(0x6a4b976ef75137b3c770,25,51),(0xc55cb2e848e4468b480,27,36),(0x15fa6653671412e1a878,27,52),(0x1a522cf551b233e791750,28,36),(0x18f6db1e1bd8ca747148,29,29),(0xac3b796767eb45810e00,29,49),(0x39da04a2912a665146cc,29,50),(0x3033db1baf6e06ba9cc0,29,52),(0xef7a530e23e58aae48b8,30,34),(0x12048c5d6c9ee924309f8,30,36),(0x1ca23daa5cbb6c125f4,30,37),(0x5931d34541fab8d28546,30,46),(0x10180c7d2e46c7d453440,30,52),(0x238fe024deced187c940,31,34),(0x5156f76354354ba3023c,31,49),(0x4262f4c71f98c13fe58c,31,52),(0x1d5fde76d86e6214ac00,32,37),(0x4f3a55503b7756c5a84,32,44),(0x3cd199e86d7b13d9490,32,52),(0x1637f3ea3b38efa18710,33,34),(0x577330de39bee8da7b80,33,37),(0x191d6a28468c0bb22220,34,40),(0xf1df63ab5cb65c8b6f0,34,41),(0x16e3394c4bd8335b6e3c,34,43),(0xffa57422f048e526c36,35,44),(0x52c2215dad27e23150cf4,35,45),(0x689df803de7283f9cb4,36,43),(0x1720331291cf1294c24,36,50),(0x3da662b0834bad3a31f8,37,42),(0xce6186ab428ebec8e73,37,44),(0x38c617e2b49d1d81652b8,37,46),(0x2327d52b68ebe8e8f84a,37,47),(0x4475a6c6134aae718,38,44),(0xeb0e76550c7ff5a4f,40,44),(0x6a4ea795758f599f624,40,51),(0x1df03f32b08fe783eb2,41,47),(0xd17a9535aa0aae60c82,43,52),(0x8976fa3efd04aeb454,44,44),(0x73b7f00d4f8ccebbe80,44,46),(0x2adfe2a52d5b301c6cdb,44,47),(0x4eea28373e4e67e8c83,46,49),(0x2736739027ba882af3962,46,50),(0x249b905a0a0bc4dbe56c2,46,51),(0xd404076f47e51e4ebb4c,47,47),(0x16ab8231bbc602430ab94,50,50),(0x1a697875d8b70a43f1352,50,52)]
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
theorem conclusion : AffineWireTree.Solves t46 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N46

namespace W113Vega13.C09.N47
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t47.length := ⟨by decide +kernel⟩
def p : Fin 23 → CachedRows.Data := ![⟨2,0x2534ad77290a7fe9c9fa2,0x1100100111200,[.raw 2 0x17df57f 8 0x132020c04012a02]⟩,⟨2,0xba595e84bb5af131a3f4,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020134020b04]⟩,⟨2,0x67d3ec65c97346ff23d0,0x1002101111000,[.raw 2 0x1fdd57f 8 0x12e020133020b04]⟩,⟨2,0x5540e0fff411a1329a60,0x1001001210011,[.raw 2 0x1f7ddf5 15 0x13402010401320131012701250209]⟩,⟨2,0x10466dce2bf55dfb92664,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x1340219321930012c01293222141e0a1b0a140a106413]⟩,⟨2,0xa7c252ae40064bdf3e4e,0x1101001210001,[.raw 2 0x177ddfd 8 0x134020b04012702]⟩,⟨2,0x41edba7baddd979f082,0x1001001110002,[.raw 2 0x1f7d5ff 33 0x1340201c83302c531082c022b01962401961f321d32183214018213641004bf17]⟩,⟨2,0x95dbb81825925580916c,0x1110011000211,[.raw 2 0x15f5ff5 28 0x1934042c012b02de240196230a1e0a10780e01c81101330132012e06]⟩,⟨2,0x566a590aa6d306ed53ba,0x110210000111,[.raw 2 0x35f7fd5 10 0x1330224020b06012e02]⟩,⟨2,0x6c6d8280f9b82253b108,0x1001201111000,[.raw 2 0x1f7d57f 10 0x12e0201330224020b06]⟩,⟨2,0x2bb5e27d5f3b0d37e7e8,0x1000100121100,[.raw 2 0x1fdf75f 31 0x12f02322c012b1929012609e223141e0a1d0a1c03fe1b141a02980d0aad17]⟩,⟨2,0xfc4f5ad41f535b83aaa6,0x1101001111002,[.raw 2 0x177d57f 28 0x72c02de230420021e041a0216019412480e040d02ed130133022404]⟩,⟨2,0xde71be318766f0e63088,0x110110201100,[.raw 2 0x35d7f5f 15 0x13201310127012502090134020104]⟩,⟨2,0xc5aed2785ea8b19be4ac,0x110110001112,[.raw 2 0x35d7f57 33 0x1c83302c531082c022b01962401961f321d32183214018213641004bf17013402]⟩,⟨2,0x72844d6364e5d7af3556,0x1001010121100,[.raw 2 0x1f7775f 39 0x62c012602ac230a1a78183c0e02c50d1934042c012b02de240196230a1e501d0a10280e01c813]⟩,⟨2,0xea0532719e74d3acb5b4,0x111001020011,[.raw 2 0x357dff5 49 0x42c01c3230220011e511d011c021a01160113290e020d01cd171931372f012c6424021f0a1e161920180c0f0a0e018715]⟩,⟨2,0xd6aafdcbd58be837894,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12d020132020604]⟩,⟨2,0x147a76460532f006cfb6,0x1011011000211,[.raw 2 0x1d75ff5 25 0x52f1e2e1e2d012c1e2a3224021f0c15160e020d5a15013202]⟩,⟨2,0x10bbfe10e50495cdac30,0x10110001112,[.raw 2 0x3dd7f57 14 0x1330130012e0224080134020b04]⟩,⟨2,0x7446e6e5ca674c6e9a,0x12010000111,[.raw 2 0x3df7fd5 8 0x13302012e020b04]⟩,⟨2,0xf5a3164ce4bfa8edb054,0x11010000211,[.raw 2 0x3d77ff5 26 0x1330201c8344b32082c022b039024321e64113210500e02c513]⟩,⟨2,0x21d659505f6cc49fbdc0,0x100100111200,[.raw 2 0x37df57f 25 0x13202052f1e2e1e2d012c1e2a3224021f0c15160e020d5a15]⟩,⟨2,0xbbdde5f4f58858838f6,0x11011020011,[.raw 2 0x3d75ff5 13 0x12c192a012919070132020c04]⟩]
def pts : List (ProductTerm t47.length) := [(0x14300bd508dbe41a4d38e,12,43),(0x146c49108eb2051bb17c,13,44),(0x13fef0354b4e7a463daee,13,49),(0x8e798ffe197551fc080c,14,25),(0xee15c66dae616a292054,14,31),(0x256dcc898e23fe7fb37e,15,44),(0x18d26bd00d0028b340500,16,16),(0x10f3b5a8018a0c814bcc8,16,20),(0x1e6661452f14e74d3a18,16,21),(0x7074b52c6eb234dea2a8,16,22),(0x1aa27afcc38e709a11184,16,32),(0xeeb6bf8fe7a9549dcc6,16,41),(0x5b5d2e9349791675795e,16,43),(0x59b7c0bb816b2e691d94,16,44),(0x2428cfaabc69468e848c,18,29),(0x42f83eadffe60c1cf191,18,44),(0xcc81bd1fec7dcdfc2534,19,29),(0x21722e54d380f06951da,19,43),(0x9da687e427435ee4092,19,44),(0xcdaa7f899ac82908e0a4,19,52),(0x153c2398e341e58e3f768,20,20),(0x4d58311b35e506a641c8,20,25),(0x17b1bca232342a33d304,20,30),(0x25232c8fd2fabbc20c80,20,41),(0x6706c389a9dec1f40c18,21,25),(0x258e59c67c36c1224f,21,44),(0x7878e68ac158e40b2d48,22,25),(0x3d61fa07a7048f341c696,22,45),(0x289e09d2976bd7fd7d7f0,23,51),(0x4d8641bb2b22fc508fdac,23,52),(0x6ce90c336081504c3408,24,24),(0x339c3af6df180c4f639bc,24,50),(0xd338ba5aedf00f06458c,25,25),(0x20170818d9066a345043,25,44),(0x1f60f6593eeab8798568,26,44),(0x460d930035cbecfd3d40,27,30),(0x537212a91fed05aa079e8,28,36),(0xd45ea8be4ee9f15c2d16,28,37),(0x1692611b62c733f2dda70,29,29),(0x21b8b4b3e25297fde4068,29,30),(0x91d397e4b622049afeac,29,31),(0xfcb27658bd0b8378210,29,32),(0x287042cb95babf9cf912,29,43),(0x565c1124adebfa422cf6,30,37),(0xabff6b4a5a3989ed02a,30,38),(0xb0ac0a1da4575831ca3,30,44),(0x28c20328c8e2c706c3ad4,31,49),(0x39752e1842cf6157ba12,32,37),(0x2d29a8cc27b99921e67f,32,44),(0x43d8d070f3d5aed0fc2,33,44),(0x10211b2ac5f49cd17479e,33,49),(0x82f574220b0ac57a7eae,36,38),(0xb79b97a289ebd867792,36,40),(0x1611d3c0b42c1df2c80d,38,39),(0x74c80698da83226d8f1,38,46),(0x12a194c8f34eed4d5571,38,49),(0x2e50a83c212f382ae1da,38,50),(0x160a4a8a2374cb89ac8,38,51),(0x4ca134c307dd6a7d677,40,44),(0x36cc526366e77f02d178,40,46),(0x376df6bd339202eb811c,40,49),(0x624e4a1225f82c4f151c,40,51),(0x3442f50d10fbb3e7a0ca,40,52),(0x13556325f71d7d7254bf,41,47),(0x4512a8eeedbadbe4d6ad,41,49),(0x52d1324361d6308c2b19,41,52),(0x268902c7732cb8363d4,43,44),(0x2df9c97f6aed866b556d,43,49)]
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
theorem conclusion : AffineWireTree.Solves t47 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N47

namespace W113Vega13.C09.N48
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t48.length := ⟨by decide +kernel⟩
def p : Fin 9 → CachedRows.Data := ![⟨2,0x25559ac147e60249c8,0x1100100111200,[.raw 2 0x17df57f 8 0x12f020b04012a02]⟩,⟨2,0x99af682e6b4642d7e,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12f02052c01fa230220021e021c681b041a360e020d028913]⟩,⟨2,0xc6586cf6e8aa38fc,0x110101020011,[.raw 2 0x35ddff5 44 0x1932082c022b05ee2402de230a200a1e01a01d0a130a10500e03a917062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x20efdfbd748cefe774,0x1020110101100,[.raw 2 0x1fd775f 38 0x1320131022f01270125020b042c01c3230220011e511d011c021a01160113290e020d01cd17]⟩,⟨2,0x3f2fe536a024b5a3c,0x111011000211,[.raw 2 0x3575ff5 25 0x52c01fa230220021e021c681b041a360e020d028913012f02]⟩,⟨2,0x98e64f544633855ec,0x2111011000011,[.raw 2 0x3575ff5 8 0x132020b04012f02]⟩,⟨2,0x161243a71edf2df418,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x12e02013002]⟩,⟨2,0x29f2f02ea0472efc2,0x121001010011,[.raw 2 0x377ddf5 38 0x42c01c3230220011e511d011c021a01160113290e020d01cd1701320131022f01270125020b]⟩,⟨2,0x1711cf4c61935336e2,0x110010002111,[.raw 2 0x35f7fd5 6 0x13002012e02]⟩]
def pts : List (ProductTerm t48.length) := [(0x4111bdb382677a63c4,1,27),(0x11bd1abce0e0124dc,13,44),(0x4520fb4c82cff8584,14,16),(0x24c94a6daae7b80aa,15,44),(0x605c11495ea1f2f00,16,25),(0x17b8a63afc14615df20,16,35),(0x3ee964e929f255824,16,36),(0xfeb8114cf8738198,16,43),(0x3dda4b180f1522b9c,16,44),(0x4b4ed6900fe350d040,16,45),(0xac313a6088305e6bf0,16,47),(0x6ff5a71fc6afd7aff8,16,48),(0x474bcc564b661e2,16,50),(0x67e244e3fec3d08e70,18,35),(0xc1ca68c993920e30,18,39),(0x25e79aa681fa1fd068,18,42),(0x7ed8209081eda826,18,44),(0x96466d608a907cb58,19,25),(0x1bd7547bdf1e52e250,19,27),(0x21289dfd8fd4aa3e64,19,29),(0x8ca002c354839bbc0,19,34),(0x88896c5abcbaec40,19,43),(0x4e82fc2fffeea2c2e,19,44),(0x14780568107dbc873e,19,49),(0x1779e2a83845bf897c,22,25),(0x2a4df1c8ad0b6b488e,22,49),(0x25002ac0fef53f438c,23,34),(0xb9e314807c2ab55738,24,35),(0x4aebcb7ea7e168ce,24,44),(0x536563c0a9c8e24a60,24,46),(0x4d37b4698e13319cc,24,47),(0x18cb0d9edd15471f8,25,25),(0x18fcd90bdc919da194,25,34),(0x39d1f1316e443119e8,25,35),(0x73109ed08850cd9f08,25,47),(0x12328f55381020df48,25,48),(0x6e2b5cfd7b42a120a,25,49),(0x405cad0b262b40d160,25,50),(0x386f88c73b0c58950,27,27),(0x3ff2a830b7d9007e8,27,29),(0x13479e21b6a47be588,27,30),(0x61382d0dd78f8c0c54,27,34),(0x534bc371af798bbeea,27,39),(0x24e3396453bc979cc,27,44),(0x1ada364492aee43be8,29,30),(0x23c64a7d8d491fc31c,29,34),(0x377aaca0775d6626e,29,39),(0x122b852877f4065c,29,44),(0x15587637c55cbcb44c,29,48),(0x1a1beaf5ddbf7742ec,29,49),(0x72ff5b837ad64ee10,30,31),(0x8672082278396b1f00,30,36),(0x266df45e4ce183493c,30,50),(0x3b9cb60a986faa32,31,44),(0xaddb766c04ebae716,31,49),(0x42cfb5b82965087776,32,46),(0x148e516575a13dc50,33,44),(0x2071e07b26cb22b4e4,33,49),(0x186ee80a500ec30ff0,34,34),(0x3842fe1e0167b413ba0,34,36),(0xe94792fde1de85e8b4,34,39),(0x9776a613226254d0c,34,43),(0xd90bc95f0a59069e6c,35,50),(0x17d7d22bfd5e8b5120,36,36),(0x26876f5bf8fb04b5c4,36,39),(0xcf6a066ee19da78e,36,40),(0x486bfd42b3f1b92dc,36,41),(0x5f5c582bc97ee39d6,36,43),(0x1cfcba26e2d920dff3,37,46),(0x165a24c3831cd8ee77,37,50),(0xae8721d16b7dc43260,39,46),(0x49f739fa012b690b12,39,49),(0x7671c463e3a726f43,39,50),(0x3d0c9c5392ed93e6,41,44),(0x9254002dd2fe9f3e,41,49),(0x5f1648cde55b84577,42,46),(0x3b5461ab8743edbb,43,44),(0x58595edcf82bdd016,43,49),(0x4e8dfe5ae7aa232e,44,44),(0x57805f7e53ced0e26,47,47),(0x6205c8ce7d55279300,49,50),(0x5940605ffea7ca3d39,50,50)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t48 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N48

namespace W113Vega13.C09.N51
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t51.length := ⟨by decide +kernel⟩
def p : Fin 13 → CachedRows.Data := ![⟨2,0x94545dc78fce5a61f1fbc6,0x1100100111200,[.raw 2 0x17df57f 8 0x12f020b04012a02]⟩,⟨2,0x2a712b9eb4d03e431dd118,0x1101001210001,[.raw 2 0x177ddfd 8 0x132022304012702]⟩,⟨2,0x44e4cc2c4c7a92a6459382,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12f02052c01fa230220021e021c681b041a360e020d028913]⟩,⟨2,0x3afae0ce3ec810b949abaa,0x2010010000111,[.raw 2 0x3df7fd5 8 0x13302012e020b04]⟩,⟨2,0x354d9a13c90acfe92e7e04,0x2110010000111,[.raw 2 0x35f7fd5 8 0x133020b04012e02]⟩,⟨2,0x47f01a07a89925a65a2492,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020132022304]⟩,⟨2,0x571e9239685c8f9f3e1676,0x1101201010001,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x2b9053655a261036f55ace,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12e020133020b04]⟩,⟨2,0x1f5e53eb37bdd34f1a8d24,0x110010002111,[.raw 2 0x35f7fd5 6 0x13002012e02]⟩,⟨2,0x81fee4cda3470785a3fde,0x1101001120001,[.raw 2 0x177d7fd 25 0x1320223040f330531012c0527041e041d041b0418020f1413]⟩,⟨2,0x10b0c2701f560680469048,0x1001010121100,[.raw 2 0x1f7775f 38 0x62c012602ac230a1a78183c0e02c50d0533012c642432230220021f161d0213080e020d3c15]⟩,⟨2,0x21c1a72be7252445dacca4,0x111011020011,[.raw 2 0x3575ff5 31 0x322c012b1929012609e223141e0a1d0a1c03fe1b141a02980d0aad17012f02]⟩,⟨2,0x844839809c94b24d76dc4,0x110010021101,[.raw 2 0x35f7f5d 11 0x1930012b01261907013102]⟩]
def pts : List (ProductTerm t51.length) := [(0x31c32a4e415edc88b43ba2,11,43),(0x3e4cd4d07246bb8722488c,13,48),(0x4ae804763b0936a406b2d4,13,51),(0x63187237f0e2b16442d40c,14,14),(0x10dc9746efb5b34ba8e98,14,44),(0x4a8f0b2f86bdcb94d00b02,14,48),(0x102d65cfef775a2dcbd9bc,15,44),(0x45b2a307e43f6de4c7beec,16,27),(0x2402772216876c4a49e6c,16,30),(0x59aba2e8d2bb3a5075435c,16,32),(0x1610a38b55c7e7908dea36c,16,34),(0x19552d2ed4c940fc85d2df4,16,35),(0x7f16a6a0eb1e74cbe4f76,16,43),(0x1db4505a92f71d6aea9410,16,44),(0xb5c0674a7a9f77b39b4bd8,16,51),(0x8dc0e48981d8ad51d3228,17,17),(0xd5e8d87d2070ddb0fe4dc,17,25),(0xac99b75b82fcbb4298b30,18,25),(0x357d5979210b7b1ede69f8,18,27),(0x131d7c3522f6d97967522,18,40),(0x8fa05c71727221c41991a,18,43),(0x12811c984fca59e77a697f8,18,50),(0x1e55abbdfcb557b484e914,19,25),(0xacfa1e512ddee6e534b878,19,35),(0x8abc177f3c7b8ff7f2b08,19,44),(0x103e1d0d1f230ebafe6acc,20,25),(0x18792cd0c6acc67fd3d5f4,20,37),(0x5cc75d0da826f737f3edf0,20,42),(0x3ebdef35f20f6101c84bf2,20,51),(0x4b3822a7c37c8446ae1b6,21,44),(0x15dc39d68b1002a5fde11c,22,25),(0x1115b681fe3a0726759bd86,22,51),(0x15235c7b33d42f7f3bf457c,23,35),(0x961195e547b0f99a5f73a,23,37),(0x6d3bc81170a7f40bd641c,23,40),(0x8eed2fb6f9e31907e06e,23,44),(0x69fc853b553baf2e39ae0,24,30),(0xa60c8e8c6f5c1965667386,24,46),(0x44b90af05b2e03fdaa7ac,24,47),(0x9886ef830cefbe232c569e,24,49),(0x7c2194f2d148a22f7955c,25,44),(0x965af6e982c174ec528ac4,25,46),(0x1dfef14df4c688f1e937c,26,44),(0x950d15f2d99924c6719608,27,30),(0xe11cfc8d08906da7e7b5e,28,50),(0x216184e03eac0d008d2090,29,29),(0x2fa55991b13862b525f1f4,29,30),(0x4d86345d555492105c84b8,29,31),(0xb5eb37ceb95e0af2117fe4,29,36),(0x5b18adbccde995c815fc4,29,41),(0x24cb019f2e9766847583e8,30,30),(0x8c3fa4e8cf48f7189fac78,30,36),(0x2a9612d06a0aa7aee1f91a,30,49),(0xa7f6a4e7d362e4743992d8,31,34),(0x9b7bfb275bc19db546fdac,31,35),(0x9a6e169d8181e251921168,31,37),(0x577c1236ac27aae54936a,31,44),(0x31b1737cae8b7ebb68c2b0,32,36),(0x304e9ae470339c7a53df5a,32,49),(0x5ca80740af3162d1bf052,32,50),(0xacd291f708c3eb37a86978,33,34),(0xba27e3ca4295d152efb46,33,44),(0x2772cf6ba8eec420aeece0,34,38),(0x468f0ce8c74f45bf2e8eac,34,41),(0x97e0c24af3d9c0d5a98cbc,34,51),(0xf27d3c873148f289b0f23c,35,50),(0xaddb6e0ad37e8475cf492,36,38),(0x129854ef0f6689ad7b9b7a,38,47),(0x277857c602fefc2c3608c,38,49),(0x12b424ca6b77a8780a680b0,39,39),(0x1d63d5869374cffe62193,39,41),(0x200d5816afd8e6feec0a04,40,42),(0x104faaaf165e9367648c2,40,44),(0x338b64f31183312d67eb,41,44),(0x26795faf977cad436713a9,41,51),(0x129746056314afd9caf27ae,42,46),(0x9454891be1b32cf0c041,43,44),(0x1142774779cfaea6dd088c,43,50),(0x603187e98c16385b2c4762,49,49)]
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
theorem conclusion : AffineWireTree.Solves t51 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N51

namespace W113Vega13.C09.N52
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t52
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t52.length := ⟨by decide +kernel⟩
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3478c4465af87e34d380c,0x1100100111200,[.raw 2 0x17df57f 8 0x12f020b04012a02]⟩,⟨2,0x2699df6621512a45e12ac,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12f02052c01fa230220021e021c681b041a360e020d028913]⟩,⟨2,0xaa31c75da00cb6e099a8,0x1101001210001,[.raw 2 0x177ddfd 8 0x132022304012702]⟩,⟨2,0x232fd16d784704cebf238,0x1101201010001,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x2434d8c7b80e4e76dd688,0x102101111000,[.raw 2 0x37dd57f 6 0x13302012d02]⟩,⟨2,0x15d2a6e535299e2b0ee74,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020132022304]⟩,⟨2,0x42206accb70f045cf4e0,0x1000110121100,[.raw 2 0x1fd775f 31 0x12f020704042c01c3230220011e511d011c021a01160113290e020d01cd17]⟩,⟨2,0xdd3e3840993ceb38f0bc,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12d02013302]⟩,⟨2,0x93f4f211fcb4a5d21318,0x111011020011,[.raw 2 0x3575ff5 31 0x322c012b1929012609e223141e0a1d0a1c03fe1b141a02980d0aad17012f02]⟩,⟨2,0xeb48456799a214ba53c0,0x110010002111,[.raw 2 0x35f7fd5 6 0x13002012e02]⟩,⟨2,0x242b65d7416ceecf6538,0x101101211000,[.raw 2 0x375dd7f 10 0x13302012d0224022306]⟩]
def pts : List (ProductTerm t52.length) := [(0x125fdcd7050de4623eeac,12,43),(0x39e89de93a74c2ae2fca,13,44),(0x11c8aa26539ddfb3b4940,14,14),(0xed12f13d2981462c9a28,14,16),(0x140524dfe3b1b57cad04,14,44),(0x788fba70d09d305601a18,14,50),(0x6bd58911e89e87aac496,15,44),(0x4455605a0ce271cb7078,16,16),(0x2f3e2d982a4a43b319d68,16,30),(0xb3a605a26c7b3763b700,16,32),(0x73696a4723cb358aded4,16,43),(0x61adafa6daddc0bcfc1c,16,44),(0x73f7e0109c8fbc45be20,18,37),(0x9ccf5208271b802fb0f0,18,43),(0x118cb578b338bdecb57e,18,44),(0x3899d7b738081d52175b4,18,50),(0x25fc5d06ae1a8e98684,19,43),(0x604da3819ace13c8b0be,19,44),(0x7beaa6a95a232fb7b8590,20,35),(0xb4d8a7fecd6a468e988,20,37),(0x31f3d5e4f20f044acea6,20,44),(0x6188c10a3c10312b44a8,20,49),(0xa23b1b3812d298146faf0,21,45),(0x34cef30dbb6a7a0f7eaf0,22,37),(0x73e76b2a29b0d0b1da410,23,35),(0xb2874cf2acbb7645e36,23,44),(0x2c5435cb80982b7707ac0,24,34),(0x4520469c4eb6d8a076e3c,24,46),(0x31935af0c75deb4e6a08,24,47),(0x2f264376df68ca87344,25,41),(0x78399990ad6215b7254,25,43),(0xad01ee14d363c039dad8,25,45),(0x1be35470fb31f40837350,26,36),(0x16298554a8c50d7b992540,27,36),(0x2fd57bc97e2e214c5ef4c,27,51),(0x8440d5996e1e08b9e9c0,29,29),(0x706c4ad2b7f8776758f0,29,31),(0x36b0f2e7519dbac8d9088,29,36),(0x454db19987ee4210d3490,29,39),(0xf6bcbd288c648697fc,29,40),(0x114d4a5920a604db30540,31,34),(0x738896dab3d28552bf880,31,35),(0xaff9fa38096d4d06a9dc,31,48),(0x93c75cef9260f7cbe2a78,31,51),(0x390e453030f3bfb767388,32,36),(0x18186e78f5b5d124d79c,32,49),(0x107dc720988874725212,33,44),(0x118f94cf7ec83bb7724c98,34,36),(0xbc85e324f517af4020d4,34,38),(0x9c1cc763af9d56b6cbc8,34,41),(0x7dc843c443ca12bb006c,34,43),(0x5499d6550dbe6d4689c58,34,49),(0x365aac7e366a49564ca58,35,36),(0x8b011a70a0286e5a04d0,35,41),(0x16baab7d55034105b020,35,43),(0x6a7e4a5e539ce764e9e94,35,45),(0xda762a1b1ddc87f766d18,35,47),(0x7bd71416d0f8c52fc6534,35,49),(0xa47151cc1998a93bf47c0,35,50),(0x165a0021bd780414e25ec,36,38),(0x12760ed51f122b5b3054c,36,41),(0x83ec4f4bfa0e1a46c55c,36,43),(0xa14215fd174d3617ad964,36,48),(0x752aa86624e551762c788,37,46),(0x379dd4a76c1b5a23b29c,38,46),(0x1e4d412c95aa82ba41e0,38,47),(0x48d2f500023eaa3478c,38,49),(0x7ff6b7139bea379840b4a,39,39),(0x6a19b16d5e98a71b0f1c,40,42),(0x3f9999a246328c2ad6c,40,44),(0x2a7399b7ddecda43fc3a,40,50),(0x3b9ceadb5b9e9e2fbb1a,41,49),(0x4bb2657733a3ae2eb78c,42,46),(0x7f030d59765b7a07342,43,44),(0x535fcf9d9d5b15dc0301,44,47),(0x52444e38f27e447f0cb,44,50),(0x681485a587e20c1a1ca92,47,47),(0x943ceb020828f031dbd7e,47,49),(0xae06b2fe69c874ce17b2,49,49),(0xaecd5abd90040a178ddfc,50,51),(0xd196b20df608a7ede4e8c,51,51)]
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
theorem conclusion : AffineWireTree.Solves t52 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N52

namespace W113Vega13.C09.N55
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t55.length := ⟨by decide +kernel⟩
def p : Fin 12 → CachedRows.Data := ![⟨2,0x15b558ee5f2b00ebc98,0x1002100111000,[.raw 2 0x1fdf57f 25 0x13402052c01fa230220021e021c681b041a360e020d028913]⟩,⟨2,0x1475293bb66c139fb54,0x1100100111200,[.raw 2 0x17df57f 8 0x12f020b04012a02]⟩,⟨2,0x3104f3789d447d3d6fc,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12f02052c01fa230220021e021c681b041a360e020d028913]⟩,⟨2,0x5c66c518631000ee70,0x1001200111000,[.raw 2 0x1f7f57f 23 0x13402192f062b012901fa240a1f3c1e3c1b3c0e02ac11]⟩,⟨2,0x5c1d4ebe1d29937494,0x1101200111000,[.raw 2 0x177f57f 10 0x134020b04012a022404]⟩,⟨2,0x181d293aa82107d4cec,0x110211000111,[.raw 2 0x35f5fd5 23 0x192f062b012901fa240a1f3c1e3c1b3c0e02ac11013402]⟩,⟨2,0x7de9615ef8a442d884,0x110010002111,[.raw 2 0x35f7fd5 6 0x13002012e02]⟩,⟨2,0xf64164e7e1f3bca48,0x10211000111,[.raw 2 0x3df5fd5 10 0x12a0224040134020b04]⟩,⟨2,0x25760210da4b176aca8,0x20010101110,[.raw 2 0x3ff7757 19 0x132023234012b012832240a200a1d1e0e320f]⟩,⟨2,0x38125d4eb2b2ff69e0,0x1121101010001,[.raw 2 0x175ddfd 19 0x3234012b012832240a200a1d1e0e320f013202]⟩,⟨2,0xe22b10972c30c41dc,0x111011020011,[.raw 2 0x3575ff5 31 0x322c012b1929012609e223141e0a1d0a1c03fe1b141a02980d0aad17012f02]⟩,⟨2,0xa048c4485f9fbee354,0x11011020011,[.raw 2 0x3d75ff5 13 0x12c192a01291907012f020b04]⟩]
def pts : List (ProductTerm t55.length) := [(0x7172b83453adc9f208,11,44),(0x34b119bd1435dec4664,12,44),(0x236080b9b636badbd20,13,14),(0x1cd758dffa5a721f128,14,14),(0x23a554331ecf513b918,14,16),(0x16a8558dbd41ec440b0,14,21),(0xa28edc0bb489aca588,14,32),(0x1c8d5fea14224c683c8,14,35),(0x32b00baf5cdd83b030,14,40),(0x23818a5abc4f255810,14,44),(0x3cd1d7edb35368aa06c,14,47),(0x575bb5fb451a962634,14,52),(0xa4044e3f542a9e9a80,16,16),(0xf7ecbcebba175836f8,16,21),(0xd719d27a731d7be6d8,16,32),(0x4eb2cab30855c7a394,16,43),(0x2db08562cd37d7b958,16,44),(0x3b21f952c72bc8815ec,16,50),(0x9131fa11d7eb3d75b0,17,17),(0x5252dfd6613a8dc268,17,19),(0x1f9bb92dddb9957ca0,17,32),(0x5d0caea88619b28e90,18,18),(0x2bbe58313a1e74b5dc,18,40),(0x3ea9a5ff512aab8fc,19,38),(0x16e65ddf2bd0c65378,19,43),(0x9ff11ca38e2ade2088,20,25),(0x53e86eac65ecb99c78,21,25),(0x8520348bf0a4eae908,22,25),(0x6a2702cb0be9c7e91a8,22,35),(0x142bba59efe575a5a0c,22,37),(0x34ee22ab3d63db1f6e,23,43),(0x590eae33de63e5870e8,23,50),(0x624c428918cc8de000,24,27),(0x4b6d53ad24cac8e1c0,24,30),(0x577516617297c9d92c0,24,34),(0x21e6874dfc84f5e8e,24,43),(0x103ed1c10cd8d943058,24,50),(0xdbb9de648cc4a334f8,24,51),(0xd4984c3a2d702696c,25,41),(0x136b6a9fd05311b37a,25,43),(0x22d2f7379f33e044e8,26,35),(0x531b2e91d952dd6f580,26,36),(0x3bdb243113ae259da,26,43),(0x64506cf4624ba26c8c,26,47),(0xb17d47fba371f378c0,27,27),(0x5cdd949df9a12a4090c,27,51),(0x1edc4461e349454acf0,27,52),(0x6ab87ef26d60eda6040,28,36),(0xc6f7952ed668add10,29,41),(0x49a16db8ee54556898,29,44),(0x12aa8984d6e3aefe888,30,30),(0x2457278dbb7f04fbd0,30,36),(0x254ad20766f1e825758,30,39),(0x34215a41a50f883920,30,43),(0x2b22f81f2a4e0e6a18,30,47),(0x7c9bc224da403f6d70,31,32),(0x1ef27a9cbf986087d8,31,40),(0x21fb11ff6e6ddc20134,31,50),(0x4a5b88e4a4a0cecf4,32,44),(0x6ca3fb1efca5dbe968,34,43),(0x152332791d41d98ca98,35,38),(0x172a426791195c1d474,36,38),(0x15dcfa600e6169b8954,36,41),(0xb5f82463fed54e1e6a,37,44),(0x1d31f6e440b8e68ddba,38,52),(0x2e03b1370a5d9e3b4a,39,43),(0x6442a3321b7778e6,40,40),(0xa0bf029a4297bd723a,40,42),(0x33aa484aad0d8cd3e,40,44),(0x1ebbccc84f12ac8a48,40,48),(0x108167212b5d3bc2aa,41,42),(0x9130c86102b9de4de,41,49),(0x1b87d3f568791921d,43,43),(0xa41966c7a2c68ee07,43,44),(0x4820103665530c3cb4,43,51),(0x4bf7ccfbfec5bfde0,44,44),(0xfc1eeeae2b75b2f120,44,47),(0xfcdb68622278fcdbc,44,52)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 1
def width : ℕ := 95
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
end W113Vega13.C09.N55

namespace W113Vega13.C09.N56
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t56.length := ⟨by decide +kernel⟩
def p : Fin 6 → CachedRows.Data := ![⟨2,0x240083d7fc3569574fc,0x1100100111200,[.raw 2 0x17df57f 8 0x12f020b04012a02]⟩,⟨2,0x18e1b68cc91efe539c0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12e02013402]⟩,⟨2,0x4cba96ffe9e31072a8,0x110012000111,[.raw 2 0x35f7fd5 6 0x13402012e02]⟩,⟨2,0x12b0c2b7a2b0f9d27a,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12f02052c01fa230220021e021c681b041a360e020d028913]⟩,⟨2,0x24d102d71ae92ffe198,0x110010002111,[.raw 2 0x35f7fd5 6 0x13002012e02]⟩,⟨2,0x6d9090060ab5b5b342,0x1000110121100,[.raw 2 0x1fd775f 42 0x3234322f012c012832240a191e180a1064110532042c01be230220501d021c021a02132a0e020d01cd15]⟩]
def pts : List (ProductTerm t56.length) := [(0x3430a6e4d815fec3e60,11,17),(0x947069b68fb1f824be4,11,29),(0xb33d73d8a271ce83e12,11,47),(0x537364298b947e0fddc,12,14),(0xef913891430e496f00,12,16),(0x30b2f7c70e10bb18494,12,22),(0x4b02582bf94d46b9f6,12,44),(0x3f89008152fd0745d4,13,44),(0x4583e04c8a37513830c,14,35),(0x19f1c37853d2683174,14,44),(0xa14e364b0d537f5a4,16,16),(0x2924b16bc9d9f8e04,16,19),(0xc3d43a967aab2371cc,16,29),(0xf3e28ccbc6164e33b8,16,34),(0x7324be3a0b0713ad330,16,35),(0x3c18dd831d80ce46f6,16,44),(0x62edee20b85e50c7fe4,16,45),(0x1c02d34d73b829c9696,16,47),(0x1f438b07fa12faebc4c,16,50),(0x18c3cd33bbd14f019fa,17,37),(0x316cffe81d45174b640,17,47),(0x7cc5dab6454854df6,18,37),(0x45a7b2426a94dc41e,18,40),(0x26026effd647ba1024,18,41),(0x145b963f4fa1a40480,18,43),(0x42d8239d95219fa31a,18,44),(0x20dfd10457533fda40c,18,50),(0x38da4a05221f73cfe38,19,34),(0x1997e224dc03bd5892,19,44),(0x18017da8e15458f6e00,20,34),(0x77cce72b2594a7dd85c,20,35),(0x6c77d91eb4840784dc,20,50),(0x101f654bdf66201f60,21,44),(0x294d54f174f9f0ad6,22,44),(0x11ba41ad6ed728a8984,23,34),(0xb251b6a0992a440498,23,36),(0x23c6dab823b0d51f08c,23,50),(0x490e8bdbd4b8a45604,24,24),(0x2e9144bb9f43cb10d74,24,50),(0x8817b9343ec29fd678,25,25),(0xeeed7661a395145350,25,34),(0x55d05cf5715795fa0d8,25,36),(0x16568e2ec40f68ac0,25,43),(0x337f091474d748d814e,25,45),(0x1a7a6b15d0e6b9e4fd0,26,36),(0x101153532d296ad518c,27,36),(0x361e56d0be0531a611a,27,51),(0x9fadafc01f0273a08,29,29),(0xa88c7447ed18c0127c,29,35),(0x2f46d8e1b6cadaf410,29,37),(0x2c638c5d1715ed1f4,29,40),(0x168d9be9aead70b594,29,41),(0x38e478bb9fe8950f69e,29,48),(0xcf90fae8d4c0f33eb2,29,52),(0x280e65e2ff782596b38,30,36),(0x4b73c7049fd434c0458,30,51),(0x1202d8d5950ecb39ddc,31,34),(0x296b53387928efd2a1c,31,36),(0x9d458608dd9334772,32,44),(0x31d19023864aa3ca53c,32,49),(0x414aafb3f9ae1cb05a,32,51),(0x53d27e8da6799c9c3bc,33,34),(0x10cea159a3f74c136c,34,41),(0xbda931bef47170084c,34,43),(0x5ce0c3db65fea1b4176,34,49),(0x3675dccd05adff15e6,35,44),(0x22d6c9a88368f01b308,35,45),(0x2d86fcd9f60f27e15c,35,49),(0xb89dcc9d12c0768f304,36,39),(0xbad6df84e7e20f963a,36,43),(0x4b7a221c3e98e469748,37,42),(0x1be8cd2294216833b0,37,43),(0xab895ee834e584d6563,37,46),(0xfe31645ba0754b3416f,37,47),(0x2b8427331cdcf3d83a,38,49),(0x3916fda52d97e2872,40,40),(0x5560368f811e2b6716,40,50),(0x1bb2ebe086882fbd2d,41,45),(0xf4d3c6d59379ca9eb,43,46),(0x2b52549c9bb9bc12ae,43,50),(0x67aa8ef26718289efd,43,51),(0x303fa1aa716f786d8,44,44),(0x172be066cbc6e09cf48,44,47),(0x131f43346eae6406182,47,49),(0x1892f445fcb0898d9fc,47,51),(0xb1ca11a7542dadb86f,51,51)]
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
theorem conclusion : AffineWireTree.Solves t56 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N56

namespace W113Vega13.C09.N57
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t57.length := ⟨by decide +kernel⟩
def p : Fin 14 → CachedRows.Data := ![⟨2,0x10fe78031453b03473376,0x1100100111200,[.raw 2 0x17df57f 8 0x12f020b04012a02]⟩,⟨2,0x2da0e1dbd39074940552,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12f02052c01fa230220021e021c681b041a360e020d028913]⟩,⟨2,0x6a48447174fea8c8b16,0x1001001210001,[.raw 2 0x1f7ddfd 25 0x13302052c01fa22361e021d021c341b041a3610020f028913]⟩,⟨2,0x4bc1e6293fc4dae26ec6,0x1101001210001,[.raw 2 0x177ddfd 8 0x133020b04012702]⟩,⟨2,0x653ef11193f4e165c640,0x1001001110002,[.raw 2 0x1f7d5ff 19 0x133020a300a24011d011b0118011401120a0f]⟩,⟨2,0x616315e5b2155f66c696,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020133020b04]⟩,⟨2,0x3af55a25b77df5e0954,0x110110001112,[.raw 2 0x35d7f57 19 0xa300a24011d011b0118011401120a0f013302]⟩,⟨2,0xbf491cac1e0bdf07e10,0x110110201110,[.raw 2 0x35d7f57 25 0x52c01fa22361e021d021c341b041a3610020f028913013302]⟩,⟨2,0x318816f282311b094d18,0x1101101210001,[.raw 2 0x175ddfd 29 0xf330a2f012b14250a240a22061b081308120411020e140b3c19013202]⟩,⟨2,0x5d84acf1c1d6a9ad87da,0x110010002111,[.raw 2 0x35f7fd5 6 0x13002012e02]⟩,⟨2,0x42bd0be6397e1d66a7f8,0x110010001112,[.raw 2 0x35f7f57 19 0x130020a330a24011d011b0118011401120a0f]⟩,⟨2,0x2754320c617322717cde,0x1000110121100,[.raw 2 0x1fd775f 31 0x12f020704042c01c3230220011e511d011c021a01160113290e020d01cd17]⟩,⟨2,0x394898845008a3b9cf36,0x1001010121100,[.raw 2 0x1f7775f 39 0x62c012602ac230a1a78183c0e02c50d1933042c012b02de240196230a1e501d0a10280e01c813]⟩,⟨2,0x3ffd6cb4b5b39df38eb8,0x111011020011,[.raw 2 0x3575ff5 31 0x322c012b1929012609e223141e0a1d0a1c03fe1b141a02980d0aad17012f02]⟩]
def pts : List (ProductTerm t57.length) := [(0x27dc5cadb4ad9fda5a740,9,31),(0x113590c2de1c407863310,11,17),(0x2c57c476344704b60c40,12,43),(0x9fa2fd12e2b73eeb8d6,13,44),(0x15aea27dd5ec086467e4,13,51),(0x180f8b3fa406a9237670,14,14),(0x1bbbc20ee7292b4a1a9a4,14,16),(0x27e689a958683208b93c,14,22),(0x67b6ff5e278e4a0d594,14,44),(0x3ecef3e7d6655d498ad6,14,45),(0x1fb2a0c152c2c342cb8a,14,48),(0x6f055692af33d7f6607c,14,50),(0x69140be1b4fc818a4a9c,14,51),(0xb2dd04a48fb4113ea88,15,44),(0x10044a16c36a87e895278,16,29),(0x8426e5821723c146ff0,16,38),(0x2a251ac4c52ee0ba8530,16,43),(0x230da082012c8077718e,16,44),(0x1dbdd61972e97eda7d430,16,47),(0x225e88a2ad6c5c33c7a7e,16,50),(0x8bd73819bae89a3a9402,17,47),(0x6b97c896c0258b42a648,18,27),(0x1ab7d3145b7167e25a48,18,32),(0xfb33ca9bc8009508388,18,38),(0x1a2f23a0ac35bdc3130e,18,43),(0x10e2f7dc498ded421efe,18,51),(0x21b0d0c0357dcc22fe24,19,35),(0x1cc3d9cfaabdade5d04,19,44),(0x164d22d663d94096c49a8,20,37),(0x2947e7d187a064b655dbc,20,50),(0x197a98490f834781f3b8,22,37),(0x15331e2343bb872c2e4,22,44),(0x12f45e263980e2f48428e,22,45),(0x5b69776f8c668db0cbc0,23,50),(0x33bb5ae119ea9920c1c8,24,24),(0x27b44581f3b37ff8f588,24,34),(0x9d9b9ebb113a5d7ed1c8,24,47),(0x10ba331f3950536d77134,24,50),(0xfc2c312b4ec3c8cae94,25,25),(0x4ecdcf5d889d2ebf68e4,25,37),(0x11ea79a4e8772e66f5e10,25,45),(0xefa3ba242d5e0085ce12,25,51),(0xd840c758d9142e831f8,26,44),(0x2fc06b596415da69b0f0,27,27),(0xed5da54b13f9d981d58,27,31),(0x8534b5b838b8fd174,27,48),(0x731c483d6d6d635aa2a,28,44),(0x7dbb772d9420b6a927cc,29,29),(0x24e613ef07edd8d55710,29,30),(0x219cf08b424f637ff47b4,29,36),(0xd84f1d07adccb01e699c,31,37),(0x341f8287cfffe9f0c5a,31,40),(0x146c24dbdf3286b72b748,31,48),(0x64e58c2087a36ca88de,32,44),(0x5332a7fc32f6dc63490,33,44),(0x537af1d20c4b658a60d7c,34,36),(0x4d1b3743977235bf42cc,34,41),(0x313ed51f1cffd206da5f8,34,47),(0x3a2420160829e8345a7de,34,49),(0x1bcbf7cc7597ab89551c,36,38),(0x8791f9162854f156990,36,41),(0x70a9c01781711cb60779e,36,50),(0x1b4388ab65f601192df56,37,39),(0xec1706aaceeaeba9f6,37,43),(0x1f8ee5bd56a80ba64a72,38,46),(0xc0299e82d11dccc4b0,38,47),(0x2400745133cb63409fb,38,49),(0x3f63858294269d16a0,40,40),(0x34d8306b660bacabfba,40,42),(0xbfa53d112af5ab84e6,40,44),(0x14b81c0df4d55eda7ec8,40,45),(0x23a7d49053a0b380208c,40,51),(0x148a08bafcf090c6692,41,44),(0x3bfe4eba3a84e9b4f46,41,49),(0xfa214f6ec4e3703bec,43,44),(0x4b2e4a03fc088131a0e,43,45),(0x1dd92fa2a3256e6d8e1d,45,50),(0x7fa2c97d44fc8d84575a,49,50)]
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
theorem conclusion : AffineWireTree.Solves t57 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N57

namespace W113Vega13.C09.N60
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t60.length := ⟨by decide +kernel⟩
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3c2db3b23d805df7cac0,0x1100100111200,[.raw 2 0x17df57f 8 0x12f020b04012a02]⟩,⟨2,0xdaad11b2623b0fdbc60,0x1000100121100,[.raw 2 0x1fdf75f 31 0x12f02322c012b1929012609e223141e0a1d0a1c03fe1b141a02980d0aad17]⟩,⟨2,0x208c0c97151cc41657d8,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12f02052c01fa230220021e021c681b041a360e020d028913]⟩,⟨2,0x188836133f1542ce4548,0x2001101111000,[.raw 2 0x3f5d57f 6 0x12e02013102]⟩,⟨2,0x358379f2cd2e9964e528,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13102012e02]⟩,⟨2,0x5edb8e7d91f76b886ea0,0x1101001010021,[.raw 2 0x177ddfd 8 0x132020b04012702]⟩,⟨2,0x7f00f2e151fe3f45ce8,0x1001001020011,[.raw 2 0x1f7dff5 30 0x13202192c1a2b1a2609e222028e1e0a1d0a1c02841b141a02980f0aad15]⟩,⟨2,0x20da32c4aadf0ae30900,0x110012001111,[.raw 2 0x35f7f55 25 0xd2c022b04a62301e61f1e1e0a160a12018c0e04f111013002]⟩,⟨2,0x31f8a65cd116bd70aa8,0x11011020011,[.raw 2 0x3d75ff5 13 0x12c192a01291907012f020b04]⟩,⟨2,0x74add3f3f75f31f4d18,0x11011000211,[.raw 2 0x3d75ff5 8 0x12a02012f020b04]⟩,⟨2,0xbb9849dd952e8b27180,0x10110121100,[.raw 2 0x3dd775f 13 0x12b1927012619070132020b04]⟩]
def pts : List (ProductTerm t60.length) := [(0x154b421a431c8e3e80190,11,32),(0x3939bae75d50994b6200,11,43),(0xbd6e94a634869a6100,13,34),(0x29074053a6df71853e8,13,44),(0x1729ca3b0da69c8a0e58,14,22),(0xbe3e5c61ebc70f0953f8,14,34),(0x4bea5000345c4e753b8,14,44),(0x291213554af391a41c8,15,44),(0xf2e97f7cb852df22efc,15,49),(0x92cbb28600a84af4648,16,22),(0x149e0aaaa02045d076ca8,16,34),(0x18f23a1a7d2d921b20a0,17,29),(0xea54b3b02163fd47ab0,17,32),(0x380c10b16ceaf218a3d0,18,25),(0x97163246cdf8f5c52f0,18,27),(0x139913c6ac7e82c0f8d0,18,29),(0xf44b8d0397c7271b330,18,30),(0x4e460b9cf6908ed52198,18,39),(0x10046ba30ff85207f558,18,42),(0x4d07f109746034fa034,18,43),(0xb3a108143e854d0af50,18,44),(0x105c064fbbcbde397560,18,48),(0x1eeda27a20d259a02830,19,29),(0x305801ca27d7cea38c80,20,21),(0x10dc75a8bad698be570,20,35),(0x187a8042de64986a5f0,22,22),(0x13be64adcbb7efad4970,22,23),(0xe53c63713f1cc8acf10,22,25),(0x2bd899ce70234b2305a0,22,45),(0x31a67233e9043d7b5d4c,22,49),(0x5b1f784ae10f165b2b80,23,39),(0x1089ce9a5058fcf9120,23,48),(0x4c4af8c8955b9de82880,24,35),(0x31b998581a88f59b2c0,24,44),(0x5b447e36f1b192111108,24,46),(0x477cf009cfe896310698,24,47),(0xb0148c614d6a6a8aaa0,24,48),(0x1b7ddd4bee40f6a5fdb0,25,47),(0x528d342f97c1c4b282f0,25,50),(0x67d988b05e0a66e76a0,27,30),(0x6b3ac68d08b50cc9e140,27,31),(0x1ee35ac8637e6fed9f10,27,35),(0x83c2d0a59b4c2234fb90,28,36),(0x1a800cc1a557c2b075e8,28,49),(0x3eaab208b6e1897bc30,28,50),(0xf6132d6bc3c50540e8,29,44),(0x241e9fae6c89d0457804,29,49),(0x10a19b4899c93468a970,30,31),(0x54b1f5e3c7aaa7e3fd10,31,34),(0x7c60900d5e2024ae4580,31,35),(0x2720d8debc047b492948,31,39),(0x239664b061600c6a878,31,40),(0x6d7802d4044be599718,31,44),(0x168ebecc1d46c3964f54,32,49),(0x15072ddba45cc0a6248,32,50),(0x5dcd8e38ff09640e9b10,33,34),(0x3f33d71095683c8f2700,33,35),(0x225865815e4ca5471d8,33,44),(0x14c8459e9fbf99005fa0,34,40),(0x253a86151e06c03aeee2,34,43),(0xe847e134e67de29e51a,36,43),(0x182a18d54f711f8497e2,37,43),(0x8c9d5bbd477676da58,38,47),(0x50b193a7568e37e264a,38,49),(0x56242feaeb047341aa8,38,50),(0x3384bbc522a490d5102,39,40),(0x4ca02bc3bf9048f050,40,40),(0x12c57ac04d86be68ca0e,40,42),(0x2da553e718a855d358,40,43),(0x485b13f99f87f6d148,40,44),(0x56174c78c1741392650,41,50),(0xc96f97942c2e1a3a23,43,44),(0xc0183cf09a25489ef4e,43,48),(0x76de289ce7f59a18555,43,49),(0x15feeac3565d5dbb8978,43,50),(0x70032e99c400f3d5b4,44,44),(0xdbd1a09c1b1d1a3d0a8,44,47),(0x1f4981107e120bab21b6,44,49),(0x21028450d0055ec80b3c,48,48),(0x1767385924b488652db78,49,49)]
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
theorem conclusion : AffineWireTree.Solves t60 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N60

namespace W113Vega13.C09.N62
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t62.length := ⟨by decide +kernel⟩
def p : Fin 13 → CachedRows.Data := ![⟨2,0x96303051661821e5d610,0x1100100111200,[.raw 2 0x17df57f 8 0x12f020b04012a02]⟩,⟨2,0x2617c5eb07bd9730f750,0x2001101111000,[.raw 2 0x3f5d57f 6 0x12e02013102]⟩,⟨2,0x3c255b5b70e44dbc4c78,0x2101101111000,[.raw 2 0x375d57f 8 0x12e020b04013302]⟩,⟨2,0xabfa74ee882f29fe502,0x2010010001111,[.raw 2 0x3df7f55 10 0x1330203040130020b04]⟩,⟨2,0x4c89d83bac2f70e7b568,0x110012001111,[.raw 2 0x35f7f55 25 0xd2c022b04a62301e61f1e1e0a160a12018c0e04f111013002]⟩,⟨2,0x77ed9355c431e7da986,0x2110010001111,[.raw 2 0x35f7f55 8 0x131020304013002]⟩,⟨2,0x1fa06efecc3fcffb8782,0x2010010000111,[.raw 2 0x3df7fd5 8 0x13302012e020b04]⟩,⟨2,0x4aa60b3016e87b06a3a,0x1000100121100,[.raw 2 0x1fdf75f 31 0x12f02322c012b1929012609e223141e0a1d0a1c03fe1b141a02980d0aad17]⟩,⟨2,0x183a1f87a32ffd8478c,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12f02052c01fa230220021e021c681b041a360e020d028913]⟩,⟨2,0x1565479128a9a3fc10c,0x111011020011,[.raw 2 0x3575ff5 31 0x322c012b1929012609e223141e0a1d0a1c03fe1b141a02980d0aad17012f02]⟩,⟨2,0x358302b4ea980ba27df0,0x1020110101100,[.raw 2 0x1fd775f 33 0x1330132012e06042c01c3230220011e511d011c021a01160113290e020d01cd17]⟩,⟨2,0x31a0d70cc3602f897c00,0x1021001010011,[.raw 2 0x1f7ddf5 25 0x4b330530462e022c4623201d041502120210100e5015013202]⟩,⟨2,0x188a440b80bf989044d8,0x110101020011,[.raw 2 0x35ddff5 45 0x19337d31062c012903f42401fa230a200a1f01a01d0a1301fa0603a917062c012602ac230a1a78183c0e02c50d]⟩]
def pts : List (ProductTerm t62.length) := [(0xb8276d5d9518875300cc,1,24),(0x362010bf80b4824e9a0c,11,14),(0xdbbaa15c505cbf8d56c0,11,17),(0x88fb42f3203b85d283a,13,44),(0x4580e4b8489f5e10a294,14,14),(0xc86e1e3ac267a12a890,14,19),(0x23b317d3a0508b4d614,14,27),(0x800b363e33896eea7b6,14,44),(0x4a61f7731b528285d58e,14,49),(0x136825c07800a937c040,15,44),(0x821fd9fc0160a07ce730,16,35),(0x23bc6fd415267b16c5b2,16,42),(0x85a76a52a9196e043b0,16,43),(0x1548f9a346557d63f289c,16,47),(0x22d5c9f94d6afb5aee74,17,19),(0x1802d4b04fe487c0ad18,17,24),(0x6772086d559c2cbd1c4,17,44),(0x5d649b7494dc94050938,18,25),(0x40492211068e3a25b38c,18,27),(0xe040c44b106d2e3a28c,18,29),(0x109d08243c591a75c6b2,18,37),(0x7fe1c417b3afa431b876,18,42),(0x45de9ecdc8d84e27bc2,18,43),(0x1364aa896f6e997a9fb2,18,44),(0x525f3d9a0deede2531ae,18,48),(0x62a1189b8f4b6c51a8ca,18,50),(0x16d45fa12578b77a97e8,19,25),(0x47aa79726b3cb00521d0,19,29),(0x2fef95bb1c4b219a4248,19,30),(0x2486ff683bf458c4264,19,38),(0x3195b7b5376cbc5b6e6,19,44),(0x359fdd7a39d5e602cea2,19,49),(0x4beae61aecdd7b9e764,20,25),(0x9d5f0040cd1d4bb75c0,20,30),(0x263910f65eb6cffbb8c30,20,35),(0x56edddf45a781f976c5c,20,39),(0x2dc50b7e68fcb6d79e1e,20,42),(0x7966146f347010c82e,20,43),(0x24a2b67a5a033413fcc,22,27),(0x88480c63161899d2415c,22,37),(0x136d6495542c44b4f4b66,22,51),(0xc016a5827f243e0568c,23,25),(0xc042430b19384a94f420,23,34),(0x9cc1ad00ff11d76206c0,23,35),(0x4d9c5137504fccf5bbf6,23,48),(0xba13963da9477d18c8,24,30),(0x9fa585bb68b1b31f869c,24,35),(0x1cd19aeb83e5b5c89130,25,31),(0x726c9a402ef1d42a1044,25,36),(0x3751568f20c39379608,25,44),(0xd8cbdf05994b35e93f42,25,51),(0x266cceab6a2bed5cbb8,26,44),(0x1b6c2dccbedcd6e210a0,27,27),(0x85a8e3029335b5f3a240,27,30),(0x22afc172d08f232552a4,27,31),(0x204aa3f7b3cb0e7895e,27,44),(0x18d04b369708316a32d48,28,36),(0x25131dbed98ced403324,29,29),(0x116c3d91b82b4b0259380,30,36),(0x30af6d7db5bc64e1f46,30,44),(0x933fad6c8b9954554bf8,31,34),(0xb94cb395f81df54ee78c,31,37),(0x147ebeb74e7e15bbbff8,31,44),(0xe98524e29cf65ab820e0,31,50),(0x5e7d42ab229b17f12d6,32,48),(0x4eb419ab82b3ceb57ee0,33,34),(0x1036499cad0d6f014482,34,40),(0x130ee500813a92e02586,34,41),(0x22b89914aff6e6d116f2,34,43),(0x297fb40ed0f7fc76382,35,40),(0x1a7b9f2681036f6c260,37,43),(0x71d3287e42657f1f28f,40,42),(0x2c74fff57a55222175e,40,51),(0x7fd46272e2cd3de427a,41,51),(0x776707d59013c93e5d,43,44),(0xce99b6d987d97bccff3,43,48),(0x30fe92b9e71e4d81118,43,51),(0x10e7f1bd615712bcb629,44,49),(0x276750cc3b3fdc7598706,48,48)]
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
theorem conclusion : AffineWireTree.Solves t62 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N62

namespace W113Vega13.C09.N64
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t64.length := ⟨by decide +kernel⟩
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2f9d54bba63c26f4fedb4,0x1100100111200,[.raw 2 0x17df57f 10 0x1330131012f06012a02]⟩,⟨2,0x193315b7dbf932b7b6e30,0x201101111000,[.raw 2 0x3f5d57f 6 0x13302013102]⟩,⟨2,0x196bd455d42f34e5b3ea8,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12f02052c01fa230220021e021c681b041a360e020d028913]⟩,⟨2,0x123ec7e71bb1c141738be,0x2001101110000,[.raw 2 0x3f5d5ff 8 0x130020131020304]⟩,⟨2,0xefe8a8b1a17defef5ca8,0x1001101210000,[.raw 2 0x1f5ddff 28 0x130024b337d31042c012b02ac2302ac22501f0a1e141b1e16029315]⟩,⟨2,0x1440c9e65fe057de7262,0x1001101120000,[.raw 2 0x1f5d7ff 24 0x1300264321931082c072b281e281d281a1e10460e01c813]⟩,⟨2,0xf06fc64dcdeb9e8a167e,0x101101211000,[.raw 2 0x375dd7f 10 0x13302012d0224022306]⟩,⟨2,0x52bcb4a2d70b36564d00,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13102012e02]⟩,⟨2,0x13d3d832e204fb408d9a4,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13102013302]⟩,⟨2,0x85507ff8ddc7c2f89f38,0x110012001111,[.raw 2 0x35f7f55 25 0xd2c022b04a62301e61f1e1e0a160a12018c0e04f111013002]⟩,⟨2,0x46d6fc362fffd1da9ea8,0x1001010121100,[.raw 2 0x1f7775f 46 0x62c012602ac230a1a78183c0e02c50d01fa310b2c012907b62403c2230a200a1f02a21d0a150a1303c20605ee17]⟩,⟨2,0xae93cdcfbfecdae85ff0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12d02013302]⟩,⟨2,0x798294f834adfc1e174e,0x110010021111,[.raw 2 0x35f7f55 24 0x64321931082c072b281e281d281a1e10460e01c813013002]⟩,⟨2,0x1b6fad4ca02f6127007b2,0x1001020111000,[.raw 2 0x1f7f57f 24 0x134027d317d30192f062b01293c1f3c1e3c1b0a0e02ac13]⟩,⟨2,0x33d2502c4f6d896a11de,0x110101020011,[.raw 2 0x35ddff5 46 0x1fa310b2c012907b62403c2230a200a1f02a21d0a150a1303c20605ee17062c012602ac230a1a78183c0e02c50d]⟩]
def pts : List (ProductTerm t64.length) := [(0xbed6691327cfba3cee2a,3,43),(0x144a4bf4d175c867f69d0,11,17),(0x6a319ea353a80632486ae,14,49),(0x51891624fd163c560c10,15,44),(0x2093bd6ceea0a7e0e829c,16,24),(0x10115045f997ee50221dc,16,26),(0x20ee1ba6ff4c7dc6aa6d4,16,27),(0x1432e6ce40fcac1f2abc0,16,30),(0x3405a7e0d0c3b980f7c2,16,43),(0x5f9b2494e18e5dc1770e,16,44),(0x29df162b89d48b7015fd2,16,47),(0x7de490c7da40f390aac94,16,49),(0x132e90872fa68513fc7e8,17,34),(0x817302b49f3eb5eb818a,17,44),(0x8d939334a8d00edcf2c5e,17,48),(0x2c410eb955e24a0b78d4e,17,49),(0x17e60dcffb025275f7e40,18,25),(0x7085e69148e2041437bc,18,29),(0x22483d0e5b16d4675e890,18,30),(0x69150f55c93aa848ed710,18,35),(0x2ffa16a221eeda9d8b0cc,18,42),(0x2289f18a68a323c325c4,18,44),(0xf55298c4fedab689610c,19,29),(0xf0141e040cb7a19c2c64,19,30),(0xa9469f6da00ce1464e224,19,34),(0x1ced16bdcd40a50dce4c,19,35),(0x70f2961f64be14d5f7f0,19,44),(0x3ae2803a12b89b45fc980,19,48),(0x54ec8b381614d6223107e,19,49),(0x23f1aac14a1d203243608,20,30),(0x15889fc0575006cc18315c,20,35),(0x6bf796168744a7dd3f4e2,20,39),(0x28936168110f113a495c,20,43),(0x7ace0a9fa7e4d11b60a24,20,48),(0x16cb4cdea10b3e2dd6478,21,36),(0x318a11a078b36fd6f8c52,21,45),(0x2297c5dbf4d8d7f7483fc,21,52),(0x119c71a6eb8a7201970f4,22,29),(0x3399acfa93b5155abe6a4,22,36),(0x22170009db917058e4de,22,43),(0x155a074fc3e54d68d64a,22,44),(0x9ecf3329c29b85034345c,22,49),(0x7c04a67708980b05f08ee,22,52),(0x5f3ac2c0b54a030fda0a0,24,35),(0x17203d0ea5fe80a01e3f0,25,45),(0x422903e615e2aeac5bf6a,25,48),(0x196f3975f97eb2a6a1550,26,34),(0xe5594f320af4febac354,26,48),(0x5b58f4ab12bef01aabe5c,27,51),(0xf55298c4fedab689610c,28,29),(0x80b17be40f40fff3097c4,28,34),(0xc91a7c988d57fd2677a4,29,30),(0x719b0ff4f5e0c75e78830,29,35),(0x192df1ae7cffca274100,29,43),(0x219ab79e3dda48eb7b954,30,47),(0x2f013fe9c5d5a3ac6611c,31,36),(0x53f86eb17fbb096003942,31,39),(0x5927c38cca3db608d937c,32,34),(0xd358e4e2de33aa1ddd4,34,41),(0xed5a79ff75ef57e23686,34,43),(0x9c1fa2c1b30b52d9a2b6,35,44),(0x530ebc81f318d218d430,36,40),(0x1085e0c4f6f9346b8697c,36,41),(0x22d27ec8dc78fc12bde5c,36,43),(0x1cb21158fd8457cfb400,39,40),(0x7eba8cfdb129a91dc50,41,44),(0x9a590dc1415e6a78ba46,43,46),(0xe307848583a87c613d46,43,52),(0xb43278eb47fac515158,44,44),(0x289b6f8a12600f362510,44,47),(0x1206231307ae61e8bc941,44,49),(0x14d58860f42c51d5c4f2,44,52),(0x190b0210e5e6cba6c7b17,51,51)]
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
theorem conclusion : AffineWireTree.Solves t64 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N64

namespace W113Vega13.C09.N65
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t65.length := ⟨by decide +kernel⟩
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1430dbe334bf0800,0x1100100111200,[.raw 2 0x17df57f 10 0x1330131012f06012a02]⟩,⟨2,0x86d9b6a3624a980,0x201101111000,[.raw 2 0x3f5d57f 6 0x13302013102]⟩,⟨2,0xe7e28107dae640,0x2001101111000,[.raw 2 0x3f5d57f 6 0x12e02013102]⟩,⟨2,0x2fa639001b81540,0x102101111000,[.raw 2 0x37dd57f 6 0x13302012d02]⟩,⟨2,0x679f33502ed71a0,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12f02052c01fa230220021e021c681b041a360e020d028913]⟩,⟨2,0x1763ba9c15f0280,0x1000110121100,[.raw 2 0x1fd775f 46 0x19321931322f012c012632240a1f141914186413042c01c3230220011e511d011c021a01160113290e020d01cd17]⟩,⟨2,0xa9f2b73d9088000,0x2110010001111,[.raw 2 0x35f7f55 8 0x131020304013002]⟩,⟨2,0x63dceb0fe761260,0x110012001111,[.raw 2 0x35f7f55 25 0xd2c022b04a62301e61f1e1e0a160a12018c0e04f111013002]⟩]
def pts : List (ProductTerm t65.length) := [(0x700d2dd5b4ead460,1,48),(0x39067a9724125d70,3,49),(0x36b23c4747862a0,15,44),(0x28d10376d4294e40,16,27),(0x2896746aa592d40,16,30),(0x4c4316c403fe5de0,16,35),(0x1c03c371ab0c4900,16,42),(0x878e671a9b096e0,16,44),(0x967e55090d2a000,16,47),(0x4eeaca402d41f700,16,48),(0x71d431b4c2fdf770,16,49),(0xcf913a0a1b62320,16,50),(0x380d7e34ea0e0f00,16,52),(0x9bc12c071bf7c0,17,44),(0x51d9d90b766d0c0,18,25),(0x8c1221ac37d4dc0,18,29),(0x22601391d6ea1700,18,35),(0x1c830d1c8f1d94a0,18,39),(0x2bcc8e37e9ba480,18,44),(0x15fa83a7180839c0,18,48),(0x31ce9e9660f49a30,18,49),(0x2d8fb11c78d6bac0,18,50),(0x14721cc2fa67380,19,30),(0x41ee8f6e5b439fe8,19,34),(0x1ea2a94b454c720,19,44),(0x337388be5b3536a0,19,48),(0xd3a0ebba6261cb0,19,49),(0x31df25a327e23be0,20,35),(0x101a15a2f5278080,20,39),(0x1d0fdd5973d6d180,20,50),(0x8a1cfd00c8eafc0,22,25),(0x3216493b4e9559a,22,34),(0x2575ee40b681cd30,22,37),(0x66e6904a7b3180,22,44),(0xd9cf08922da340,24,30),(0x30993dd5dc0ce40,24,35),(0xfe0bfe203384740,24,39),(0x671ce5e19b059380,25,36),(0x6d73095a497ac0,25,44),(0xc7943c3920df2e0,25,45),(0xc339e644b94dd00,25,48),(0x7c812c6f50de0,26,44),(0x1d73c845a04c09c0,27,51),(0x12325588032c2e8,28,34),(0x2ec775382be0500,29,29),(0xbcc0990b3b92100,29,31),(0x12208b5f65f9cab8,29,34),(0x128750403a59420,29,43),(0x21ae26e037c5a4dc,30,34),(0xebab4c2118fc900,30,36),(0x47689e56b14ecfe,31,34),(0x2b57dc2c89df0b0,31,37),(0x7cfee446437b7a20,34,34),(0x5484d7fdf5024e6,34,35),(0x4f516f319cb44a23,34,39),(0xe12d60633d22cd,34,43),(0x47a451e7a6dc55c,34,44),(0x1275ba0578fa450,34,52),(0x341adc61255bc780,35,36),(0x31751332de467e70,35,37),(0x5661ad63cad8340,35,44),(0x9d4ca7b35d3b0770,35,45),(0x4aabc571157bf150,36,39),(0x2c4680414be7980,36,40),(0xa2efb03aadceb0,36,41),(0x4b801495d6c88fb0,36,42),(0x1cd7bcac1b4b910,36,43),(0x24b7daeed2e4d720,36,48),(0xbf63404a1e52a140,36,50),(0xc2213a85975718,37,42),(0x636bdbb540f80,40,43),(0x1bccff3eabb78,41,44),(0x1adfee9559a080,44,44),(0x1ec8779b9887ea0,44,49),(0x20aa9e4fce48d4b0,46,48),(0x36f24921bc149060,47,48),(0x46402c1b203daed0,49,52),(0x4440473816643bf0,51,51),(0x3f37de7b76763cb0,51,52)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 1
def width : ℕ := 84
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
end W113Vega13.C09.N65

namespace W113Vega13.C09.N67
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t67
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t67.length := ⟨by decide +kernel⟩
def p : Fin 17 → CachedRows.Data := ![⟨2,0x29aff0468cbd951082e60,0x1001001210001,[.raw 2 0x1f7ddfd 25 0x13202052c01fa22361e021d021c341b041a3610020f028913]⟩,⟨2,0x233005d8575d5cd35ca74,0x1100100111200,[.raw 2 0x17df57f 8 0x12f020b04012a02]⟩,⟨2,0x14d0c300e4f03965a99e4,0x1101001210001,[.raw 2 0x177ddfd 8 0x132020b04012702]⟩,⟨2,0x28eb79df4a64a5bc80da8,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12f02052c01fa230220021e021c681b041a360e020d028913]⟩,⟨2,0x8d0238d1e478d61edc28,0x2101111000,[.raw 2 0x3fdd57f 8 0x13102012d020b04]⟩,⟨2,0x208ef2ee2de60e5c126d8,0x1102111000,[.raw 2 0x3f5f57f 24 0x131021932042c012b02de240196230a1e0a10780e01c811]⟩,⟨2,0x304d7e6fb2480c8826fc,0x1110012000111,[.raw 2 0x15f7fd5 24 0x1932042c012b02de240196230a1e0a10780e01c811013102]⟩,⟨2,0x2aa7fd587ab1e3a52854,0x1001010121100,[.raw 2 0x1f7775f 39 0x62c012602ac230a1a78183c0e02c50d1932042c012b02de240196230a1e501d0a10280e01c813]⟩,⟨2,0xf0f7d24315b598ee4668,0x111011020011,[.raw 2 0x3575ff5 31 0x322c012b1929012609e223141e0a1d0a1c03fe1b141a02980d0aad17012f02]⟩,⟨2,0x1882e7bc527c8e20582e8,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020132020b04]⟩,⟨2,0x3ee76b571e92abcb3514,0x1110210000111,[.raw 2 0x15f7fd5 10 0x12d0224020b06013102]⟩,⟨2,0x98bbe9ed07ed3b6a64d4,0x111001020011,[.raw 2 0x357dff5 31 0x42c01c3230220011e511d011c021a01160113290e020d01cd17012f020704]⟩,⟨2,0x7cacb8baca749308f790,0x1101211000,[.raw 2 0x3f5dd7f 21 0x131020532012b1e241e232822021e0a10100e2811]⟩,⟨2,0xd21cf4a2f424f8657a0,0x111011000211,[.raw 2 0x3575ff5 25 0x52c01fa230220021e021c681b041a360e020d028913012f02]⟩,⟨2,0x36cc9aa1713d3742a214,0x1110010200111,[.raw 2 0x15f7fd5 21 0x532012b1e241e232822021e0a10100e2811013102]⟩,⟨2,0x786b33e0211012e99770,0x110010201111,[.raw 2 0x35f7f55 26 0x42c012b01c823039022501f0a1e0a16280e320b01e113013002]⟩,⟨2,0x1d57d5d4309c111192c8,0x110012001111,[.raw 2 0x35f7f55 25 0xd2c022b04a62301e61f1e1e0a160a12018c0e04f111013002]⟩]
def pts : List (ProductTerm t67.length) := [(0x548ddd26e1b841a69994,12,43),(0x12d87a300710de2374a0,13,16),(0x2ee7120729f3d9719a96,13,44),(0x23b812220c60533246120,14,14),(0x75c239167e8e5a22d03c,14,16),(0xc6099339c2f3d72af320,14,18),(0x17d87e97dcb0ce2a0dc,14,40),(0xe448a20d486d5666b168,15,16),(0x6053b2ae9f14356d21d2,15,44),(0xf4fbe8f5745f44179688,16,16),(0x3c257add1899af3d9bc,16,24),(0x511cf38042f3170af60c,16,27),(0x28152f45650438a433854,16,29),(0xe85df2be4520982882cf8,16,34),(0x2bf086abefc5e7100982,16,43),(0x424ca8c83e0eb2adce5c,16,44),(0x7f8c1584f4120ce04c56,16,45),(0x6ab620f5e9f6f472ea68,17,17),(0xd840d7f3a10098292a60,17,24),(0x16e6ac1984f015c5b3c,17,47),(0x732f0238f61b0ebb167c,18,27),(0x3224659bbf85444f72468,18,35),(0x28ccb7f65b12d21a4ee0,18,38),(0xa3dd1938ca345913880c,18,43),(0x2afadc8fb70a83f2324,18,44),(0x6a98d629c82764e43832e,18,50),(0x1ba32978ef09bbcd3fb0,19,19),(0xacf7fc23959677fd9450,19,29),(0x5d306fbf5d75dd575360,19,32),(0x2133ad68cc35da488338,19,43),(0xff0129ba9a729eddcf8,19,44),(0x479e859110874cf80d64,19,48),(0x2c443ed91deeefecf6b50,20,34),(0x1a9442c29267bbd3f7fe8,20,35),(0x594209acba5a08388f9fc,20,39),(0x6dddf7c88f03fde35a2,21,44),(0x7462586408ddc1db72cc4,21,45),(0x18cb46e3ae8ab09cc65cc,21,48),(0x54d0da2defbededbcf6c,22,44),(0x16350dacc1cfcdf7eba8,24,24),(0x754cd4ab3667cc1f6da8,24,26),(0xbc2a13fbc1b2967d2b650,24,35),(0x3274bb3276bf3e52d8c74,24,47),(0x21ec465af1856e9a88c,25,40),(0x1aab6ed2fd9ee44476f8,25,41),(0x9704551f48be619e6a9c,25,48),(0x53a2683bc42bc2051b48,26,48),(0x1e4443e23f788fc8544,27,40),(0x36ce4a3dd1ba807bb1ed0,29,30),(0xaa0f43309397ee560f80,29,32),(0x5136a902796eb5b1b180,29,33),(0x2c9536829b641ceded24,29,43),(0x3db31a6b690f098a93260,30,34),(0x64532c363f56e114000,30,45),(0x1daf5bf0182f25e655ee4,30,48),(0x196114d0c5f298c787780,31,34),(0x161d31cca64332980b00,31,40),(0x547ec1e01f169c41df6,32,44),(0x4c6233f092b6142fb338,32,48),(0x10a6e7940c039ae384a6,33,44),(0x92beac68b29516df42dc,34,38),(0xf29fd3c634d71201d628,34,41),(0x1aef40c6dd3b146620194,36,38),(0x11ce912622fa020904d20,36,43),(0xde16e7085facddddda,40,40),(0x6f7a531b4387a6b0fa30,40,42),(0x441b1162e8e3d9cd5f2c,40,49),(0x913dafed268de0b0fa8,41,44),(0xd924dd29d81d187d52a4,41,45),(0x3475b53c8bb37e7d0f7,43,44),(0x7d84ee7e74aedc8f5254,43,45),(0x12ac1b70de624e61420a,43,48),(0xd190f723d4319e2f94,44,44),(0x64857b3b72c95981badd,44,47),(0xc278b0d807d818cb4a654,49,49)]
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
theorem conclusion : AffineWireTree.Solves t67 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N67

namespace W113Vega13.C09.N68
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t68.length := ⟨by decide +kernel⟩
def p : Fin 18 → CachedRows.Data := ![⟨2,0x53174c98212cc7f00a00,0x102101111000,[.raw 2 0x37dd57f 8 0x131020b04012d02]⟩,⟨2,0xb589a5d7a38f1aa391e8,0x1102111000,[.raw 2 0x3f5f57f 31 0x13102172c022b119824089a2314200a1f14190a150a121e1005bc0e099717]⟩,⟨2,0x13370dc46d39dd6ee76bc,0x1100100111200,[.raw 2 0x17df57f 8 0x12f020b04012a02]⟩,⟨2,0x7c0ebe59da500cab2a96,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12f02052c01fa230220021e021c681b041a360e020d028913]⟩,⟨2,0xf52d6701ec03fd5f88bc,0x1001201110001,[.raw 2 0x1f7d5fd 8 0x130020004013202]⟩,⟨2,0x6b95fabba541d04fb36,0x1201111000,[.raw 2 0x3f7d57f 10 0x13102012d0224020b06]⟩,⟨2,0x21b3d3c22c124b4f2c8,0x1101211000,[.raw 2 0x3f5dd7f 33 0x13102052f072b052501fa24028e23029822061e0415021302124210740e02a719]⟩,⟨2,0x240bf3eb3c0f89abe814,0x1001201110000,[.raw 2 0x1f7d5ff 23 0x1300228320f2d012b1e220e1f021b0216081202103c13]⟩,⟨2,0x2eaf5b19a9d1a27c9ff0,0x101101211000,[.raw 2 0x375dd7f 12 0x131020b04012d0224022306]⟩,⟨2,0x2c40b47e42cba6dc6d20,0x110010201111,[.raw 2 0x35f7f55 21 0x1432012b50232822101f021e0a16320b4111013002]⟩,⟨2,0x719185427316b8dbf6c,0x110012001111,[.raw 2 0x35f7f55 25 0xd2c022b04a62301e61f1e1e0a160a12018c0e04f111013002]⟩,⟨2,0x3700aee8b9d3fdf05bd6,0x1110210000111,[.raw 2 0x15f7fd5 10 0x12d0224020b06013102]⟩,⟨2,0x920c624bced0268284d2,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12d020131020b04]⟩,⟨2,0x3f7b5a5b25a56f84256,0x1010010200111,[.raw 2 0x1df7fd5 12 0x12d02240223060131020b04]⟩,⟨2,0xae1eb479f2ce7a03638a,0x110210001110,[.raw 2 0x35f7f57 8 0x132020130020004]⟩,⟨2,0xe3090c39183fcfa18a2,0x110101020011,[.raw 2 0x35ddff5 32 0x12c78243c230221181d0a0e020d410f062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x3f262a83402e9cd75834,0x111001020011,[.raw 2 0x357dff5 31 0x42c01c3230220011e511d011c021a01160113290e020d01cd17012f020704]⟩,⟨2,0x2d7da81ace50b31f7828,0x111011020011,[.raw 2 0x3575ff5 31 0x322c012b1929012609e223141e0a1d0a1c03fe1b141a02980d0aad17012f02]⟩]
def pts : List (ProductTerm t68.length) := [(0x181ed481e7100757da038,11,19),(0x109805c950d4ab5433878,11,44),(0x75c0a20aaf1a0377cb9e,12,43),(0xc10da0deace488054048,13,14),(0x133c26b1913569e34bb0,13,16),(0xcdfa5f22e032774ebc2,13,44),(0xedb26add06834c887318,14,14),(0x569b1560712f0bfc0e,14,44),(0x4bf29091296fe286660,15,16),(0xb07c4c96568bc44c3a4,15,44),(0x819bd3e82a231974b9a0,16,16),(0x3a8aa934c67518c33b28,16,26),(0x191bce03fdd5b457a6d2,16,41),(0x463b0ca2794eff289fae,16,43),(0x282777bcacfbd407352c,16,44),(0x37d38bad4ea6a8d92845e,16,45),(0x4b038ec1b471b2e20140,17,19),(0x20ddc439bff324c7163b4,17,34),(0x1d473cf6fa5a6e36e54c,17,35),(0xd0a47c87a8bc022446a,17,44),(0xafd42e783374c77b58a,18,43),(0x46d8806de798b179b00,18,44),(0x3aab6086d3a11fbe5b3e,18,48),(0x2877fb489e88ec557a9c,19,19),(0x254902579ce6f282aae4,19,29),(0x67559cedd1d22fac02a4,19,32),(0xcaaddac922a3800a1c80,19,34),(0xce78e5be4b55b5a1a1fc,19,35),(0x11d759b454152d6667e,19,44),(0x38996ae9b56d2a33aaa4,20,25),(0x8c5ff0fc2117de027fa74,20,35),(0x10b62f10316359effde6a,20,39),(0x289e750045ea41fbbd14c,21,45),(0x791ef9be6ecb6fd1048,21,47),(0x9ed08878985b1458c00,22,40),(0x23e888997915366fa23c,22,43),(0x12b60bc5f64b6ac78580,22,48),(0x665c8e3147493ac5d06c,24,25),(0x167e25405446825386a,25,40),(0x6817bfb71c114131f078,25,50),(0x1198cc4755cce4901040,26,44),(0x2d6da0a66449bfb57e90,26,47),(0x2419b3e9b4f9a53c802bc,26,48),(0x17ffc222272547831b2c,27,31),(0x36825ee9a611687c3988,27,36),(0x10d72aece72b5a2c0fc6,27,50),(0xd3a714d924d7cf02c88c,28,35),(0x2a5398302fc1108b39e4,28,48),(0x7d5d358183d5a24a35fc,29,30),(0x3450e85c5c1bf8dd1140,29,32),(0xf0e71ff5e652d5216b8,29,41),(0x119ee1c21aebde781a8e,29,43),(0x880e563b270bd20d67e,30,44),(0x88ced87b1b873231c784c,30,50),(0x4ed3af14357691cd032,31,40),(0x1f5b0f6b0f89271a9d3e,31,43),(0x497a4266529abf2d213e,31,48),(0x6235963ca9e5d2750a4a,33,48),(0x2af9b4ed1d512a04c7c,34,41),(0x16a268e27dd81d22a19c,35,40),(0x37029bdf9c524478a338,35,41),(0x558e1295ee1777b455ec,36,38),(0x10579b307518f4fb7380,36,43),(0x57977dd99f9303016bb7,38,47),(0xc4ecbab1adf92afcc3,40,40),(0x1de89f3f7c2f2c2e96e7,40,42),(0x906ed16f31c92fa579,40,43),(0x5160b84e7f64ebe83928,40,49),(0x332a4e5d42aec092d95,41,43),(0x198215d27a9e28f656e3,41,50),(0x1daf58ca7ffe7e96b6a,43,43),(0x529cdcdb63ff2587c11,43,44),(0x19c74679e139fdacc1e1,43,45)]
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
theorem conclusion : AffineWireTree.Solves t68 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N68

namespace W113Vega13.C09.N72
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t72.length := ⟨by decide +kernel⟩
def p : Fin 13 → CachedRows.Data := ![⟨2,0x100f9a48158fa5d56c314,0x2110010000111,[.raw 2 0x35f7fd5 8 0x132020b04012e02]⟩,⟨2,0x7ca48f76d673f2de86b58,0x2010010000111,[.raw 2 0x3df7fd5 8 0x13202012e020b04]⟩,⟨2,0x36100c94d718a479d8dc0,0x1020010000111,[.raw 2 0x1ff7fd5 32 0x13202642f322e062c01264b253223642228200a1e281d281c1e141e1102ac1b]⟩,⟨2,0xac9a7edbf83d0abae2aa8,0x1101001010021,[.raw 2 0x177ddfd 6 0x13102012702]⟩,⟨2,0x59d772f558c6f056d9d00,0x1000120111100,[.raw 2 0x1fdf55f 33 0x1e132092c042607842403c223321f321901e61832110a0f01c80b05bc17012f02]⟩,⟨2,0x1421431016654bcbb72d0,0x110101020011,[.raw 2 0x35ddff5 39 0x196327d2f062c012901fa243c200a1f3c1d3c1302ac13062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x2480a874c904b0680d748,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12e020132020b04]⟩,⟨2,0x39445b1c37e1527f5d18,0x1001010121100,[.raw 2 0x1f7775f 39 0x62c012602ac230a1a78183c0e02c50d0196327d2f062c012901fa243c200a1f3c1d3c1302ac13]⟩,⟨2,0x19e6b0d3cf6ae54598e74,0x121101111000,[.raw 2 0x375d57f 32 0x642f322e062c01264b253223642228200a1e281d281c1e141e1102ac1b013202]⟩,⟨2,0x3f1a32cab8fe25c76e410,0x110121000011,[.raw 2 0x35ddff5 21 0x12f022404062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x129759e83b8fc31a3dc2c,0x1001020111100,[.raw 2 0x1f7f55f 21 0x62c012602ac230a1a78183c0e02c50d012f022404]⟩,⟨2,0x1f7167ffe3048126f0dc0,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013102]⟩,⟨2,0x1a93229c6cdb88b02740,0x1101000120011,[.raw 2 0x177f7f5 15 0x131022204012c192a012632241909]⟩]
def pts : List (ProductTerm t72.length) := [(0x929c63c5fda8999d95b38,9,25),(0xbe59b4685629278ebf8,14,43),(0x5809072caf3acbde6e18,14,44),(0x98e5022dc6d4e87c04ec6,14,50),(0x1e851ef87bf25da8667f4,15,50),(0x6ba747dadd0a4f00afb88,16,31),(0x102724be9ae31c1c1f6cf8,16,34),(0x456a43859c4cefc6048e0,16,35),(0x1d28bd58f57bb01e87dc,16,43),(0x87cdf44a53d6197900b8,16,44),(0x8b85b2eeed0e32970eb8c,16,50),(0x24e966f3531c2eaebaba8,17,19),(0x14b29861cb99ea6729338,17,24),(0x245b2839dcb182b4b5f80,17,25),(0x8326483e80167e77cd20,17,29),(0x2ac158f7127c0ed5c0658,17,30),(0x19e8299090e81dd0cf0d0,17,32),(0x17e9a12fabff08c96050,17,41),(0xd863b4e4f309ce6d49fc,17,44),(0x3c5bb92e6da5bc010c788,18,19),(0x4be03e8e3e0521695ab38,18,25),(0x1b5ae0ecf68285ecbfe580,18,36),(0xfbef94d0174a7bd870f24,18,39),(0xd95c79cdebe795f18150,18,43),(0x115ef426a65f9c79caa34,18,44),(0x383d6ab948794d5876330,19,49),(0x131f6c249842ec77470c,20,43),(0x1243834d2b2706faca3e28,20,46),(0x16b629454c9426801b7656,20,50),(0xaeb30089da171d8a1074,21,44),(0x1a035c2aa2577c83d0e60,22,22),(0x8f2a12132af5dd4945940,22,35),(0x305bde51cc49cd395180,22,39),(0xb0daf0c7648333b7068d0,22,47),(0x9910a38a7974de9ec7f4,22,50),(0x1a596389af993b59af918,23,46),(0x31dce2639bada4e589cd8,24,24),(0xa5a1b03e68abfdfba2834,24,46),(0x6de32f6b2649d91cb5788,24,50),(0xecaaafd9fcb307fdd300,25,27),(0x271d0dfe7e6e2fe2fd08,25,29),(0x2279a681202706fbcb7c,25,44),(0x3f7c8881ba35f9f467c88,25,47),(0x61c8a2fc3c1377b77894,25,49),(0x144cc4b6a227e46b3c1068,26,35),(0x9094da8157f57a877e308,27,32),(0x10ed828fecb96c529b1430,27,35),(0x166ddab765d3985f570804,27,46),(0xc4028ad7bd589c6d5d04,28,39),(0x1404c7afa3a960f98f390,29,31),(0xac81fd1cecaac11d06504,29,42),(0x40d37e8fc6face4a0300,29,43),(0x19c5b6bfb58db2f9d8e10,30,31),(0x5fe947afeae1b8a41ad0,31,32),(0x434e145ae92c08789a24,31,40),(0x1909910ff59168db7d8370,31,47),(0x57afbb3ca2652d839260,32,44),(0x1267ef4aadf867332cb628,33,34),(0x1834e3fa95e2f3d59cfa50,33,36),(0x2507bb9d87918da2c3ec8,34,40),(0x116ebc92f01a80143c00,35,40),(0x24a4e36f5badea665d414,35,41),(0x46d833b139ed1271a8e4,35,44),(0x3ea144a06cab58cb53a06,37,43),(0xbed1df7966188ebb90bc,40,42),(0x4e1645567ed798cabae0,41,49),(0x8f2c3a114b3fee71d9340,42,42),(0x7cf0b06b424100fbebf4c,42,46),(0x4086045fcecde9efa862,43,44),(0x6abd19a05a1941431962,43,46),(0x51870a820c279bbcb7ac,43,47),(0x1a840ff16b9137642339c,43,49),(0x31c6bf21bbb6f5e91b145,43,50),(0x13c5216176e1e7fe9d26,44,44),(0x68d21307b18126ca70c,44,48),(0xce7446f5e884d33306b0,44,49),(0x1141d366fcd550bd3892e,44,50),(0x148c3b1b5ce9097135c1fb,45,50),(0x101eba2c22c31851e8f116,49,49)]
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
theorem conclusion : AffineWireTree.Solves t72 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N72

namespace W113Vega13.C09.N73
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t73.length := ⟨by decide +kernel⟩
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1c3f65e78679df09a,0x1101001010021,[.raw 2 0x177ddfd 6 0x13102012702]⟩,⟨2,0x97d36e845b8ad360,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12d02013202]⟩,⟨2,0x1900a4d3d9793a644,0x102101111000,[.raw 2 0x37dd57f 6 0x13202012d02]⟩,⟨2,0xdac4aa8e9509720c,0x1000120111100,[.raw 2 0x1fdf55f 31 0x1930092c012b07b62403c2230a1e0a1901c8180a110a0f5a0e048d17012f02]⟩,⟨2,0x99a4179c624d6242,0x111021000011,[.raw 2 0x357dff5 31 0x12f021930092c012b07b62403c2230a1e0a1901c8180a110a0f5a0e048d17]⟩,⟨2,0x125201fa21282677e,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13002013202]⟩,⟨2,0x29766c66e8c89b7c,0x1001010121100,[.raw 2 0x1f7775f 43 0x62c012602ac230a1a78183c0e02c50d19311930042c012b04a62401fa230a200a1e781d280e0a0d02c517]⟩,⟨2,0x64bf65690cacd33a,0x110121000011,[.raw 2 0x35ddff5 21 0x12f022404062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x239a691a5d34e826,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013102]⟩,⟨2,0x376b45e98713c4ec,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013102]⟩]
def pts : List (ProductTerm t73.length) := [(0x7c265fde48dfba50,2,32),(0x2e06e216b2627f264,2,45),(0x23f6108f900bf5b928,11,35),(0x17b790a5f5808bb138,11,36),(0x78383766fb6b004f,11,44),(0x30d5d8b083d83dbbc,12,24),(0x18093e9efec111919e,12,42),(0x1073f60e1f16b4630c,12,49),(0x28d30bafee8b28448,14,36),(0x385d0499f41f150d,14,44),(0x1d51d773158ebbbfe,14,49),(0x5c0919b995ac5e4,15,44),(0xcbacb0a3065927c,16,17),(0x1546aa1c06f301484,16,35),(0xbf6f762d8a786ae70,16,36),(0xbdc1286fb5d0cab,16,44),(0x1cdfd19d0d99aa70,17,24),(0x40b580a3239b860,17,29),(0x83e93750f179258e0,17,36),(0x3e132fef246fdd28,17,37),(0x145a6e0c56c07f6,17,38),(0x2171f28bcf2ecc40,17,44),(0x9bf3abd1906c8156,17,49),(0x38a04298cd1cca7a4,18,34),(0xac9062ae30627dd6c,18,36),(0x4d356a2b50b71b47,18,44),(0x17e835c56ca821902,18,47),(0x106e54e444ee07bee,18,50),(0x4c026d5245bd5fda0,22,36),(0x52ecd8cdd19136f8,24,24),(0x2c142a752f5a945c0,24,34),(0xc9062f0110d46b1e,24,45),(0x180744f42f3d29116,24,46),(0x178c6d7c7811ba2e,25,43),(0x1ab71790024a8221a,25,45),(0xe51151f5c2cce0ba,25,46),(0xcf501e028beb096c,25,48),(0x1141be834284ad3a8,27,32),(0x4dfc4982f86c5046c,27,35),(0x47a28d594773fb30c,27,36),(0x1d10e5e2e18941f44,28,36),(0x1115df671039784f4,29,35),(0x218b9b2e4f0514c10,29,36),(0x178c6d7c7811ba2e,29,43),(0x6c3bcdf6ba90b98e,31,37),(0x45ed43a14e61c9f,31,44),(0x550a2768507477c14,31,47),(0x104e44d8f3bcacef0,32,42),(0x11dbed773dc5a960,32,44),(0x2bdb189e4ab6e0f10,33,36),(0x1c234c9754a6c8a62c,34,35),(0x1880e8ebc1ad97d592,34,46),(0x1d2c123564518cbdf6,34,48),(0x737ef8b257aa27c,35,40),(0x95dfb248c098131e,35,43),(0x4f8186ccd54110b9,35,44),(0x1148b8cd3523ea8872,35,45),(0x831cb160f3ea83fd2,35,47),(0x140643d3cf22af00a,36,43),(0x94bcf796fe60f665,36,44),(0x71e02a25bb019b3d,37,43),(0x3dac56628a6397ce4,37,50),(0x1534386f34a1422ae,39,46),(0x4637b07d95850f1ba,39,48),(0x54f0bc9a79d1cb,41,43),(0xba92447bfe41a6967,42,45),(0x8244fdecb400046c6,42,46),(0x6c7034a13d7001c,43,44),(0x7b0cf80d748de6c0,43,45),(0x3701186e8ed549ca,43,49),(0x49fa96be894b51e,44,44),(0xb4b6f87cb40ad8f,44,48),(0x25e69053ee19d6c16,45,46),(0x235a72afc7ba366fb,45,48),(0x1df794a2f2fcb7232,46,46),(0x4f8f74ffae7ad387,46,49),(0x2f3e87515f6a11f7f,47,50),(0x10e9582e8d269cfe3,48,48),(0x2b4bce9e718771d86,49,49),(0x38a593c432643e559,50,50)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 2
def width : ℕ := 90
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
theorem conclusion : AffineWireTree.Solves t73 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N73

namespace W113Vega13.C09.N76
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t76
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t76.length := ⟨by decide +kernel⟩
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4a8c113a251ce7c1110,0x1100100111200,[.raw 2 0x17df57f 6 0x13202012a02]⟩,⟨2,0x1d4cdc4866d1993308,0x11011000211,[.raw 2 0x3d75ff5 6 0x12a02013202]⟩,⟨2,0x11fce5938a658070808,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013202]⟩,⟨2,0xf27661a2f30ebef90,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012f02]⟩,⟨2,0x91405e3d90317efbb0,0x20110101100,[.raw 2 0x3fd775f 25 0x131025f335f2e022c5a230220261d02160213140e020d6415]⟩,⟨2,0x13c39c4d13abb4046f8,0x10110201100,[.raw 2 0x3dd7f5f 28 0x13102072c02de230420021e041a02160192130212480e040d02ed15]⟩,⟨2,0x122b17c96073caf7e38,0x1101001210011,[.raw 2 0x177ddf5 28 0x72c02de230420021e041a02160192130212480e040d02ed15013102]⟩,⟨2,0x28c37bf1110b687a98,0x1120010000111,[.raw 2 0x17f7fd5 31 0x133020293317d2f03902e642d062c012601fa233220781d0a160a1503a917]⟩,⟨2,0x1b47a530ec27c60b190,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302012e02]⟩,⟨2,0x121b8ddb1e254e04858,0x1121001010011,[.raw 2 0x177ddf5 25 0x5f335f2e022c5a230220261d02160213140e020d6415013102]⟩,⟨2,0x1c386c05a38a13260f0,0x2001101111000,[.raw 2 0x3f5d57f 6 0x12e02013302]⟩,⟨2,0x75ec11146a91bfa9e0,0x110101020011,[.raw 2 0x35ddff5 40 0x19330530052f012c6424282304201e1d0219021328065017062c012602ac230a1a78183c0e02c50d]⟩]
def pts : List (ProductTerm t76.length) := [(0xb5613c3678fd7cee0d0,1,18),(0x4bdce451e28e066010,13,44),(0xc74939eaf7ffb24f58,14,14),(0x15768c89d9ebe19d00,15,44),(0x11b04177eca367df170,16,22),(0x19672f6eb4ca9be680,16,29),(0xa75bc4a9c15760f4c0,16,32),(0x116e8fc9dcd7caa3630,16,35),(0xfe45bd010761930d8,16,43),(0x4e0ad9b0b8dc14b928,16,44),(0x6ab50e5a0e5063ab0,16,49),(0x7b81188bf229a4f990,17,17),(0x7db7a6acd8a1296370,17,19),(0x783d2c166993852c40,17,27),(0x1af55655c69eb05600,17,29),(0x8fad15be35895198a0,18,30),(0x14bb6dad5335edbbe20,18,35),(0x1807e67ea4039a3d9c0,18,36),(0xb6202f2ec45da1fcb78,18,42),(0x584d1a37139262ed90,18,43),(0x6e94df0383ebc0ff76,18,44),(0x16d23f4639e190768a8,19,19),(0x18c9b6779a053013a30,19,26),(0x18e5e48d9452fc12260,19,31),(0x13a73f7f1dada63b2f0,20,21),(0x48a3362b8aa276aa370,20,36),(0x1e347e6aa65f6361860,20,46),(0xf8177bf155bf5726e0,20,48),(0x1adfe049f849219f9e8,20,49),(0x1141e7a97577f2de80,21,46),(0x2a12c403ebc28548048,21,48),(0x3c30ea49dafd7e6f20,22,25),(0x54ce08fc5438188030,22,36),(0x13f645fa9928bec02b8,22,47),(0x1cbf94609537b90a7d8,22,48),(0x1d5dd80a63da86edb58,22,51),(0x7513f652351d223fcf0,24,35),(0x44eeb01a319c03f40,24,43),(0x1ad8a1d99e832edb100,25,45),(0x5389f6f8fb9529ee390,25,46),(0x1357efc50b001d49208,25,48),(0xe6f0bb93823035398,26,44),(0x14eb17fcf4e84df6ab0,27,30),(0x238feaade273f76f2e,27,44),(0x5c27266329b2d572498,27,47),(0x442c6edaddb3ef7c2f0,28,36),(0x1a3d5715fc354ec63b0,29,31),(0xebd82228d5237f53c0,29,32),(0x38b1551f5d11fb13290,29,47),(0x55ed042246ddf75b9c0,29,50),(0x39276283d7fe2df1b68,29,51),(0xcfd24e29144679e5e0,30,31),(0x14f8e9b2be5ed42076,30,44),(0x6f83f55fbab0079b400,31,34),(0x1098935ac0c31c1f4f0,31,35),(0x262d176a018e3e0ba2,31,44),(0xee8af618120ab05b68,31,47),(0x7c8253ae343ff9b5a40,32,36),(0x13a4b20b01d92e77898,32,50),(0x1548107f3041c74c38,34,40),(0xbd62619fc0e62772e8,34,41),(0xd68d494c3492b8c9e4,34,43),(0xfedb2507f5e3f801318,35,51),(0x5263ba40895d9c04a4,36,43),(0x42ad0ce40fdf70fe0e8,36,46),(0xe69c1049bb4625cdb0,37,43),(0xcd0e760108707b46a,43,44),(0x7acb7943971f77ce3c,43,46),(0x132dabd00e6f4cdb48,43,50),(0x5fc78351ffc9442ca6,43,51),(0xc1d93b753d8a81e1,44,44),(0x2110aaeac3144ebd55,44,47),(0xc40baeb6ffa7af6059,44,50),(0xd9ed30e72ff9e8ebdb,44,51),(0x9965d78a6b3710f3020,46,46),(0x3e841c239f1d909354,46,48),(0x147291403275e8790ac,47,47),(0xb0990b363f277ff2712,49,49),(0x6b0c79c1e047a468e78,50,50),(0xf4a75c5559b47e74164,51,51)]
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
theorem conclusion : AffineWireTree.Solves t76 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N76

namespace W113Vega13.C09.N77
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t77
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t77.length := ⟨by decide +kernel⟩
def p : Fin 21 → CachedRows.Data := ![⟨2,0x9e4c12afcca88d76e9220,0x1100100111200,[.raw 2 0x17df57f 6 0x13202012a02]⟩,⟨2,0x452474039d388cb017ea0,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013202]⟩,⟨2,0x52254ba7bb418facfafc0,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012f02]⟩,⟨2,0x2b4a2b22b7084197d72c0,0x112011000011,[.raw 2 0x35f5ff5 10 0x12f0201330132012d06]⟩,⟨2,0x359f60057c1e0972e64b0,0x1101001210011,[.raw 2 0x177ddf5 28 0x72c02de230420021e041a02160192130212480e040d02ed15013102]⟩,⟨2,0x5d4deb214ab90cf8b0ac0,0x10110201100,[.raw 2 0x3dd7f5f 28 0x13102072c02de230420021e041a02160192130212480e040d02ed15]⟩,⟨2,0x459b0f238dca920116220,0x1000120111100,[.raw 2 0x1fdf55f 30 0x196327d311930052c012b012602ac240a1e3c194618320e02c517012f02]⟩,⟨2,0x225773203b9850177ede0,0x111021000011,[.raw 2 0x357dff5 30 0x12f020196327d311930052c012b012602ac240a1e3c194618320e02c517]⟩,⟨2,0x5675500f4511a65c00d00,0x1110010002111,[.raw 2 0x15f7fd5 10 0x1320130012f06013302]⟩,⟨2,0x4ef0ce60ecd5b05a47590,0x1121001010011,[.raw 2 0x177ddf5 23 0x12c2d230120131d011601130a0e010d5f0c3213013102]⟩,⟨2,0x1fb88a9f655c74de73700,0x20110101100,[.raw 2 0x3fd775f 23 0x13102012c2d230120131d011601130a0e010d5f0c3213]⟩,⟨2,0x831cb23d5aa49717040,0x11011002011,[.raw 2 0x3d75ff5 10 0x1330130012f06013202]⟩,⟨2,0x3faea7b6109b294a7b6e0,0x102101111000,[.raw 2 0x37dd57f 10 0x1330132012f06012d02]⟩,⟨2,0x15d92cfdd0b44f1617e40,0x1001010121100,[.raw 2 0x1f7775f 44 0x62c012602ac230a1a78183c0e02c50d1930092c012b07b62403c2230a200a1e01c81d0a135a0e0a0d048d17]⟩,⟨2,0x79049e3af9647929b0c0,0x2101111000,[.raw 2 0x3fdd57f 10 0x133020132012f012d06]⟩,⟨2,0x47376db732caac9f50ea0,0x1102111000,[.raw 2 0x3f5f57f 31 0x133021930172c022b11fc2408cc231e200a1f1e190a121e1005e40e09e217]⟩,⟨2,0x24923d445a3191c980ec0,0x11011020011,[.raw 2 0x3d75ff5 11 0x12c192a01291907013202]⟩,⟨2,0x7fb636326398e0efc3e40,0x1010010002111,[.raw 2 0x1df7fd5 10 0x1300201330132012f06]⟩,⟨2,0x5629431b6bdc24173dc0,0x110101020011,[.raw 2 0x35ddff5 44 0x1930092c012b07b62403c2230a200a1e01c81d0a135a0e0a0d048d17062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x19b0ac95ae4c44585f980,0x121001010011,[.raw 2 0x377ddf5 31 0x42c01c3230220011e511d011c021a01160113290e020d01cd170131020c04]⟩,⟨2,0x39049ee64e339c80b4ee0,0x1101211000,[.raw 2 0x3f5dd7f 21 0x133020531012b1e2428231e2202130a10100e2811]⟩]
def pts : List (ProductTerm t77.length) := [(0x10238ceed7d9d584a5a40,1,40),(0x1755ca6480a22fe9e5d80,11,44),(0x3463f5ad7da089897faa0,12,43),(0x113d37e17337c4a65c4a4,13,44),(0xddb528c9532bc10ff0134,14,14),(0x2b1230c789d319da97668,14,19),(0x110cc2965f2f54c6f7c90,14,44),(0x1ef1c5ac0d8993b5442c,15,44),(0x6518a5eb00b570666b580,16,16),(0x5d902ccaefc2e667e8040,16,30),(0x55fcebf854a6edb204740,16,31),(0x3d4658959289e60dd3c80,16,33),(0x1eeeabf6504116b7bc700,16,43),(0xee70c4ed78eb49bfeacc0,17,19),(0x5d4db188b20a0dc6065c0,18,25),(0x546a384e97875a7279c80,18,30),(0x22ed1e482d6186478980,18,33),(0x5009c61ecd18f59bc49e0,18,42),(0x130e946b0013291ee9950,18,44),(0x6fe0323aa78d7ff190f34,19,19),(0x624dc87ff216f398d8bc0,19,25),(0x542753075c5f323ae440,19,33),(0x17f1de2e69f08c32e90a0,19,43),(0x1850e2e324ea585d337040,19,48),(0x12bb27a3ad8d250545800,20,21),(0xb893e8104af61c4a2ed00,20,25),(0x216f50af6fe492f64b0a0,20,39),(0xe6fc36d2b270271098c0,21,36),(0x7b24458629b9f0da02ca0,21,48),(0x251e6756b756380e6f9780,22,36),(0x108a3f4583ec20758fc080,22,39),(0x44df8810511638f42c000,22,48),(0x98bf10f9bb2d656a4e00,24,25),(0x1ccf05c90dfbf9b03d3ec0,24,35),(0xdf6d146166711c92c8c0,25,25),(0x5731dbcfa285fec30680,25,44),(0x1af7892cb992e433fad9e0,25,45),(0x12f0b0dbddb1164affc2e0,26,48),(0x12d9ceb234c249d7fb90c0,27,35),(0x10b9c1e358ea9e47c2900,28,29),(0x3ed57642e196bc89df120,28,49),(0x6b30da399aa27ab51ce40,29,30),(0xcb0eba8d3f009e9c71880,29,31),(0xe3afe2603df9c4783840,29,32),(0x4c05336078068b4c3bc0,29,43),(0x14138aecd2d89a6bfab40,30,31),(0x5877480babb8b8028b00,30,44),(0xe365a11f87b96832a7e0,30,47),(0x16f106accc95b306fb53c0,32,36),(0x7e7453fe8dcd4c5b5eb80,33,36),(0xaa3f58823f0d1b1172a0,34,41),(0xfb4f02378696309424c0,35,40),(0xdb7cedc865824122cf30,35,44),(0x116ead2c8e6561294bc80,36,38),(0x1626f0a2d471f626af040,36,43),(0x45ed65ffa26daddaac2c0,38,51),(0x1c8d5fa3284b2a1c13950,39,40),(0x49a8e71e92718d2952f0,40,42),(0x3049ea9a03b6f68e1000,40,43),(0xdeb1fbbbae79a0ce8d8,40,44),(0x1759eb34d0afd499170,40,47),(0x110d620f383bdc961b80,41,43),(0x4dca4147025012ca810,43,43),(0x1ab2e5325a0e031c5cf0,43,44),(0x20b38aa9d41faebfd6000,43,47),(0xadcfd1a9aff51a08e8b0,43,48),(0x10dc2889926b1dad833,44,44),(0x359712bc2d9f635cfb252,44,50),(0x4cfdd441560492203acc90,47,47),(0xfa60e301c32b44786b260,48,48),(0x1e056ea62bf62ac97dcf23,49,49)]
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
theorem conclusion : AffineWireTree.Solves t77 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N77

namespace W113Vega13.C09.N79
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t79.length := ⟨by decide +kernel⟩
def p : Fin 15 → CachedRows.Data := ![⟨2,0x37603871be1daa0cf1c10,0x11012000011,[.raw 2 0x3d77ff5 34 0x132021930172c022b11fc2408cc231e200a1f1e190a1203f4111e1001f00e09e219]⟩,⟨2,0x78dd1d71ff441ae81320,0x11021000011,[.raw 2 0x3d7dff5 25 0x132020533012c6e243223021916180211020f0a0e6e0b3c15]⟩,⟨2,0x43d858b575b3c82df2eb0,0x10110201100,[.raw 2 0x3dd7f5f 28 0x13102072c02de230420021e041a02160192130212480e040d02ed15]⟩,⟨2,0x4a6d6c0f83379ab264bf0,0x1100120111100,[.raw 2 0x17df55f 25 0x533012c6e243223021916180211020f0a0e6e0b3c15013202]⟩,⟨2,0x490100d5652aae11b8a50,0x20110101100,[.raw 2 0x3fd775f 23 0x13102012c2d230120131d011601130a0e010d5f0c3213]⟩,⟨2,0x317dc6e0e8097dc76ca60,0x1100102111100,[.raw 2 0x17df55f 34 0x1930172c022b11fc2408cc231e200a1f1e190a1203f4111e1001f00e09e219013202]⟩,⟨2,0x177c865b80ec1825142b0,0x1121001010011,[.raw 2 0x177ddf5 23 0x12c2d230120131d011601130a0e010d5f0c3213013102]⟩,⟨2,0x11dcb6d52ac1ca9b9f20,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1931042c012b02de240196230a1946180a110a10280e01c815012f02]⟩,⟨2,0x93f8338f6853517e0f20,0x110101020011,[.raw 2 0x35ddff5 41 0x1932042c012b02de240196230a20461d0a130a10280e01c815062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x182e3a6cde96425f510f0,0x1101001210011,[.raw 2 0x177ddf5 28 0x72c02de230420021e041a02160192130212480e040d02ed15013102]⟩,⟨2,0x67d7b9d4b2995eea5ca90,0x110010002111,[.raw 2 0x35f7fd5 6 0x13302012e02]⟩,⟨2,0x2e552d2bb5275c020c1e0,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x12e02013302]⟩,⟨2,0x10180fb9b2ba82d7e1650,0x121001010011,[.raw 2 0x377ddf5 31 0x42c01c3230220011e511d011c021a01160113290e020d01cd170131020c04]⟩,⟨2,0x1565104f0799e64e40330,0x11010200011,[.raw 2 0x3d77ff5 36 0x1320222041930172c022b11fc2408cc231e200a1f1e190a1203f4111e1001f00e09e219]⟩,⟨2,0x1465f4dac19c480c868c0,0x1001020111100,[.raw 2 0x1f7f55f 21 0x62c012602ac230a1a78183c0e02c50d012f022404]⟩]
def pts : List (ProductTerm t79.length) := [(0x4e2d632a0ac4cd5c8410,2,40),(0xbc52722e4fb68455d9d20,11,29),(0x12b0de9b35efdf4c62dc0,11,33),(0x1e4bc48a2e9cd3892072,12,44),(0x22222f0603b689590fb2,13,44),(0x6f0dbab9276513936350,14,14),(0xe009572307bdbe5acde0,14,21),(0xc4f6c4be791dcc6af49e,14,44),(0x204e42eeb35aa4d03020,14,45),(0xec8fb7e98570dd601a3e0,14,48),(0x7bbb8d7512018f8c0b40,15,44),(0x4b5bcb55c8e0a7d5af390,15,45),(0x9399216ec768b36a9730,15,48),(0x504e689a86b7097d01ca0,16,17),(0x22eac8445c58769699710,16,22),(0x2a1afe23a82f35dee6f80,16,32),(0x2d069d142458347b40540,16,33),(0x14aef7a72cb674422b3f30,16,34),(0xf6632b5e3ff3fdd45c28,16,43),(0xe7a0d6a394f543df157d8,16,48),(0x6d54b073804fd242fd7d0,17,17),(0x305641bbbf08233ced4e0,17,19),(0x3ef178d47b66685059840,17,27),(0x216b6033725893ce48c40,17,29),(0x122f6361fe8e4ffb72680,17,30),(0x3e3527939f21991ebd00,18,25),(0x1ccd4f424cc0f534d1ee0,18,32),(0x49606285e2eb77c7b5410,18,42),(0xb9cc0d47f718aee3da70,18,43),(0xb29e7c5b3fb41c2a5d26,18,44),(0x4765096e23eef5a9d5a90,19,19),(0x643ccaaeb2e86de5156e0,19,24),(0x32c2fed7e804e43245ea0,19,34),(0xda0f565d6ec211a93f0,19,43),(0x19f1071390d86eb74c6120,19,51),(0x56deb7632cd4edabaa920,20,36),(0x29bdce3a24480111bcde0,22,24),(0x1b8e97c4fdb280aaf8340,22,25),(0x9b861b17ccc616f658a80,22,36),(0x11d5a74b8b0c2ce8ff9200,23,35),(0x1ddc27a155c45dc0636a0,23,50),(0x9be4c01fccb338a33180,24,25),(0x1c7766bb9b915149ba8ba0,24,35),(0x4152597542dbdb3263b8,24,44),(0x5258e27fd2f9a8b167370,24,46),(0x5636c0e3b168b3d35b40,25,45),(0x606975583a36d7eb67fe0,25,50),(0x684f9e627cd62e7d160f0,26,51),(0x2d694b068e00e3fba2070,27,51),(0x1287fc43df5ac5bcc464e0,28,36),(0x8c0ba6ff03f36a58ecc0,29,29),(0x488a986eb5c4dfe7881a0,29,31),(0x1cd195374e5d22916990,29,43),(0x2193f04807baa9f34ab8,29,44),(0x93c3542e6438047969750,30,51),(0xfc33120923d9221b8e820,31,34),(0x44443408a0f8dd83322c0,31,35),(0x11de2dd61680c2164e1660,32,36),(0x29229129f91fe4adc880,32,40),(0x1f713c67bcf925bf2c720,33,51),(0x83dcacbc31be6472b870,34,43),(0xacaf7ef4e1534696b608,36,44),(0xb5972a25ac74aec5595,38,44),(0x119d004822ee048358f68,38,46),(0x62aadf8accfdc8f4d43,40,44),(0xf9c2277789db0f091d00,40,45),(0x43fa5f44efbb1c40608,41,43),(0x60f1c9bd415ee4b402c,43,43),(0xede65ace4f2fda40896,43,44),(0xc7ef9787b5ec845d2070,43,45),(0xafd766cbe6d086cf9138,43,47),(0x8700810817f3ca22bbd,44,44),(0x72d09669670fe7f7a327,44,48),(0x16e0898507356f9d211c0,45,48),(0x21f6bad30c7e36f398320c,49,49),(0x2159a1ccc2090df458d96c,50,50),(0x154f9bc19c94a463666b10,51,51)]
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
theorem conclusion : AffineWireTree.Solves t79 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N79

namespace W113Vega13.C09.N80
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t80.length := ⟨by decide +kernel⟩
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1bf3c7c8c45ee9ad6a90,0x11012000011,[.raw 2 0x3d77ff5 34 0x132021930172c022b11fc2408cc231e200a1f1e190a1203f4111e1001f00e09e219]⟩,⟨2,0x5f4c4b11ff622d345930,0x11021000011,[.raw 2 0x3d7dff5 34 0x13202092c012b07842403c2230a1f0a1901be180a110a100a0f5a0e07b60b03f419]⟩,⟨2,0xf8c3ec56397d2ecadcc8,0x1100102111100,[.raw 2 0x17df55f 34 0x1930172c022b11fc2408cc231e200a1f1e190a1203f4111e1001f00e09e219013202]⟩,⟨2,0x818df3f8704f88364144,0x1101001210011,[.raw 2 0x177ddf5 28 0x72c02de230420021e041a02160192130212480e040d02ed15013102]⟩,⟨2,0x798c458325148b738870,0x20110101100,[.raw 2 0x3fd775f 28 0x1310232331930042c012b0196233c1d0a121410320e01960c019615]⟩,⟨2,0x6d276ed2c72f7a2cf8e8,0x10110201100,[.raw 2 0x3dd7f5f 28 0x13102072c02de230420021e041a02160192130212480e040d02ed15]⟩,⟨2,0xf93ffe80332a6a8d3710,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1931042c012b02de240196230a1946180a110a10280e01c815012f02]⟩,⟨2,0x123509155d479fd7480b8,0x2010010001111,[.raw 2 0x3df7f55 8 0x130020133020b04]⟩,⟨2,0x23d7bb2710e7cf7fbc1e,0x110010201111,[.raw 2 0x35f7f55 28 0x42c012b01fa2302de22501f0a1b0a160a101e0e320b01e115013302]⟩,⟨2,0x9a5c8eb7898466f672e4,0x110012001111,[.raw 2 0x35f7f55 25 0xd2c022b04a62301e61f1e1e0a160a12018c0e04f111013302]⟩,⟨2,0x3ac2e697d13f0f55808e,0x2110010001111,[.raw 2 0x35f7f55 8 0x130020b04013302]⟩,⟨2,0xa1d7ac703f151e6eb924,0x1121001010011,[.raw 2 0x177ddf5 28 0x32331930042c012b0196233c1d0a121410320e01960c019615013102]⟩,⟨2,0x56b6bcdb871e1e343780,0x1001102110000,[.raw 2 0x1f5f5ff 25 0x133020d2c022b04a62301e61f1e1e0a160a12018c0e04f111]⟩,⟨2,0x4cca18c224035ea361d8,0x1001020111100,[.raw 2 0x1f7f55f 21 0x62c012602ac230a1a78183c0e02c50d012f022404]⟩,⟨2,0x416a7115093f0b0c0e60,0x110121000011,[.raw 2 0x35ddff5 21 0x12f022404062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0xf72428f24e671929260,0x121101110000,[.raw 2 0x375d5ff 25 0x4b331931322f012c012664221420141d0a0e320b6415013002]⟩]
def pts : List (ProductTerm t80.length) := [(0x1b2d175481136c7ce1ec,11,19),(0x95b8d8b3ceb25aa8a550,11,26),(0x1a7e7fda23a7744c810,13,48),(0xba02e32e079f0f57978c,14,14),(0x8873ebd824ca9e72a148,14,18),(0x1920d282681412e1c0ea0,14,22),(0x3872b76eca552e406590,14,25),(0x2f25ae2c2a50500160ea,14,44),(0x6cb6a9563ab7729d1818,14,48),(0x1f48f9cba079d9f1ae930,14,50),(0x3a77cd509e6375bb71e0,15,19),(0x8d70898fd9c926c45a,15,44),(0x220a7a4fd9bac24f2c0c8,15,48),(0xa9de88c911875dc25814,16,16),(0x20a4436776c1bdfaa9ca8,16,17),(0x2b30a853a2a5f09b8f990,16,22),(0x12e67b5471040011e5ca0,16,33),(0x46f9e4fa504bbb92d3cc,16,43),(0xfd9f79efcc5adad8f3d4,17,17),(0xee19df57f9f8065f0db0,17,19),(0x2f58b7ea11697f70da90,17,24),(0x51e780251610ee03b30,17,29),(0x6221cf7948c643eb7480,17,32),(0x26efa1d6a571c56ed000,18,24),(0x321175709b1f0b8798f0,18,25),(0x98d44dff757229095ad0,18,27),(0x710d7f8422af34b21a0,18,29),(0x6b4c366daa563d7025d0,18,32),(0x2da6bf86ef0ea3d4d29c,18,43),(0x10a8fb737990175ebafc,18,44),(0x7c5c518310e3aa1fdb0e,18,51),(0xda4edda58e5ef459f1d0,19,25),(0x4fe6615d7081b4422ca,19,38),(0x31a4fe17f7372286e60,19,43),(0x4181157333c3d6d298d0,20,49),(0x3af26bb11a5a601b03428,20,51),(0x72933c6b82e6955fcdd0,21,45),(0x32b7ee3d57e0bf89bd00,22,24),(0x253c56e78927827e98c0,22,43),(0x1f1ac4ade0f2ef910a9a,22,44),(0x1943168c1c8bd44f008a0,22,51),(0x1a733fd79d15a0651e840,23,34),(0x38b06bdbf3547086414f0,24,35),(0x989296d402c0b31ae70,24,44),(0xa77d91105fd64b0f5300,26,35),(0x42467bceb77980e63fa,27,44),(0x2b60a4e378eae1cc0c78,27,47),(0xec1913a182408f912140,29,31),(0x1bb45fd0d6d4c355bfd0,29,43),(0xfc602c3783e8bada5240,31,32),(0x35d501975ee78f57bbc80,31,34),(0x13f567732403f83abd04,31,38),(0x2d7fa43efce0985f98020,31,47),(0x15ae4c5812516978e08,33,44),(0x39577ef1d9272b4e8004,34,38),(0x386fb2e4ebd209367250,34,41),(0x445c575f20333ad0e168,35,40),(0xa9dba62242aac198bf0,35,41),(0xb445f26fec713b8618c,35,43),(0x6f2ed6b820ccde51593,38,44),(0x342e96ea02aad5a9b738,38,48),(0xad210d01e44240242cc,40,42),(0x318f3a16d52af2c7bd8,40,44),(0x1395b371b74b4c799628,40,50),(0x259091215050be5b232,41,43),(0xd573046844c16fc6eb,43,43),(0x4cd79adb2a6a42a9332,43,44),(0x2f22853c9c90f9d97224,43,48),(0x989f60dd3693fbc2adfd,43,51),(0x1c29bc0e648e743cab2,44,44),(0x9aff79dfa9e70edb68f,44,45),(0x23d4b552a185ee9970f8,44,48),(0x42e36fb8ae07ddaab473a,46,51),(0x8f8f7192e594a6e9c35db,49,49),(0x302e1ba97bad5b9b445d7,50,50)]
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
theorem conclusion : AffineWireTree.Solves t80 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N80

namespace W113Vega13.C09.N81
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t81.length := ⟨by decide +kernel⟩
def p : Fin 8 → CachedRows.Data := ![⟨2,0x325f296d5877596a08,0x102101111000,[.raw 2 0x37dd57f 8 0x130020304012d02]⟩,⟨2,0x436a6bd10348102d0,0x102101110000,[.raw 2 0x37dd5ff 8 0x13002012d020304]⟩,⟨2,0x140e84ba960948e878,0x101101120000,[.raw 2 0x375d7ff 33 0x13002482c352b07b62464213219321701f01502a21402a210320f04920e0aad17]⟩,⟨2,0x8383f55340061d2e0,0x1000120111100,[.raw 2 0x1fdf55f 34 0xe2c012b0ac624058a230a1f0a190298180a150a110a100a0f01820e05d519012f02]⟩,⟨2,0xd2d53f959d2449e00,0x1010210001111,[.raw 2 0x1df7f55 10 0x12d0224020306013002]⟩,⟨2,0x4f02c1d7c507b04c0,0x1012010001111,[.raw 2 0x1df7f55 8 0x12d020304013002]⟩,⟨2,0x8b85c3068d4d81c80,0x111021000011,[.raw 2 0x357dff5 34 0x12f020e2c012b0ac624058a230a1f0a190298180a150a110a100a0f01820e05d519]⟩,⟨2,0xe9bdf4b31f07a70,0x110121000011,[.raw 2 0x35ddff5 21 0x12f022404062c012602ac230a1a78183c0e02c50d]⟩]
def pts : List (ProductTerm t81.length) := [(0x24eca79a83278adb8c,1,14),(0x58d8c3796fff8632f0,2,45),(0x2f0f5d9fe9dbd81d90,12,19),(0x52da47af05d3a68cc0,13,36),(0x36503a78fc53db7714,14,14),(0x6d5a7d5d3d50f3900,14,17),(0x9eec21f42b02d9084,14,19),(0xda4da0d88585c3530,14,31),(0xd1143f95d5650c21a,14,44),(0x12d8725c181bb1688,14,48),(0xa43c656d2439d168,15,44),(0x60723dcf08c2be0,16,16),(0x3dfc7aca92dbe8290,16,17),(0x9803d02ba2e3de990,16,19),(0x9e8df07ba9753f630,16,24),(0x1547e15937b11d08f0,16,31),(0x1050373a048c72aa80,16,36),(0x2fddb7b44495f7960,16,44),(0xad698f9c7ca66840,17,44),(0x1f2ea909762e598a68,17,48),(0x42d5bdc23d9c04110,18,18),(0xf1e7b07dd19609590,18,35),(0x23813bc6f81f049ca0,18,47),(0x1d7844c032110b3230,19,36),(0x3bb2d81dd9cb03a00,20,24),(0x7ea07823fb370d7d0,20,32),(0xe21c80b0151b917250,20,35),(0x1ae6fb73546fdd37b6,20,39),(0x40a77725aa01f4f8,20,43),(0x11be314e6bb0f726d0,20,48),(0x135b2af6f67cb10ef10,21,45),(0x593b4d66890dbeac38,21,48),(0x86bb2298f405f6bf70,22,34),(0x6b38886b90f37a3660,22,36),(0x31f93e9b8280c8d90,22,44),(0xb6fdadce97eb73410,23,34),(0xf8fe2d2de05f9a1e0,23,48),(0x1e34461fcf770fa768,24,46),(0x289ef33f72ae1b60,25,43),(0x522f6f8b796c1e48a0,25,45),(0x102ba38719806bc4840,26,36),(0x7a2f7f7b00abf7990,26,44),(0x99b9acdc418e87800,26,45),(0x13c912c59f409a1b88,26,46),(0xa2859f27d6f78d690,26,48),(0x336f3101850c11100,27,32),(0xb93922e9c12fc388,27,44),(0x4378ce2bd327b5490,28,44),(0x423cf86de05c646a0,29,30),(0x114ce1313731bec20,29,31),(0x18355fb8af0bc2b120,29,35),(0x137f3de3a77dfc4170,29,42),(0x39d42e2ae868f9120,29,44),(0x20835cefa297c5e548,29,48),(0x27395f345db55558f0,31,37),(0x4513c3ad73391ee30,31,47),(0x14a7d655cd4c03d048,32,45),(0x112cc6e0f21bf9e4d30,33,36),(0xf8c222eab90f7a8,33,44),(0x251aaa50bd06625fb8,33,48),(0xcb1ac03d3d6688e0,34,40),(0x303ddc8201aa0be50,34,43),(0x10580679af07f4ab48,35,43),(0x88caa15b585b1faa50,35,45),(0x8e9796dfda3b0df040,35,47),(0x9a43d38873d362328,36,38),(0xa9392f3101b100550,36,40),(0x6a452f26dfd109e50,36,41),(0x498e876a17295354,38,44),(0x31be8d4ddae57892f,39,43),(0x33c41964b517d4db0d,39,45),(0x151cd93d711619f65c,39,46),(0x19fa2766cb5eaf8,40,44),(0xe2624f3fefef8eedc,42,42),(0x23cc799e87d10a3a0,43,45),(0x2e981837975dc2a28,43,46),(0x229d27edfd0e04048,43,47),(0xa840163c72a3534,44,44)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 1
def width : ℕ := 92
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
theorem conclusion : AffineWireTree.Solves t81 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N81

namespace W113Vega13.C09.N85
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t85
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t85.length := ⟨by decide +kernel⟩
def p : Fin 14 → CachedRows.Data := ![⟨2,0x4fb97ffccfcc123f3cb72a,0x1100100111200,[.raw 2 0x17df57f 8 0x12f020b04012a02]⟩,⟨2,0x6668b505f3bf6004614a30,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12f02052c01fa230220021e021c681b041a360e020d028913]⟩,⟨2,0xc00f4886f18f507b32c6c,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12f02332c1a2909e2230a200a1e0a1c04881b141a02980d0aad13]⟩,⟨2,0x385ca84a1e6d40e1adf086,0x100101211000,[.raw 2 0x37ddd7f 29 0x12d02052b01fa22021d021b021a0416361532140213040f320e028917]⟩,⟨2,0x32094c6623655f34aa3f3e,0x100102111000,[.raw 2 0x37df57f 8 0x12d02012a020c04]⟩,⟨2,0x65c8f21fe86b63c0926e78,0x1101001010021,[.raw 2 0x177ddfd 6 0x13002012702]⟩,⟨2,0x92accca350ec9993f30d8,0x1001010121100,[.raw 2 0x1f7775f 49 0x62c012602ac230a1a78183c0e02c50d1930192e112c032b0da42406a0230a20141e02f21d1415141001a00e0a0d07b61b]⟩,⟨2,0x374e412257576ab39fb19e,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013002]⟩,⟨2,0xdcd0614ffd99e40e28e40,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013002]⟩,⟨2,0x1bc7367a4ae3e204e2b7f8,0x111011020011,[.raw 2 0x3575ff5 27 0x332c1a2909e2230a200a1e0a1c04881b141a02980d0aad13012f02]⟩,⟨2,0x2525e25aff94afb118ff7e,0x110101020011,[.raw 2 0x35ddff5 49 0x1930192e112c032b0da42406a0230a20141e02f21d1415141001a00e0a0d07b61b062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x63fd9da12a241d29391c52,0x1100101011002,[.raw 2 0x17ddd7f 8 0x12e02012a022204]⟩,⟨2,0x1eaf7a8662140396fc10b4,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12a020c04012d02]⟩,⟨2,0x1b3b5479edf022ef599718,0x1011010200111,[.raw 2 0x1d77fd5 29 0x52b01fa22021d021b021a0416361532140213040f320e028917012d02]⟩]
def pts : List (ProductTerm t85.length) := [(0x3aabe7b71585b1ce1f2f7a,11,44),(0x37bb1e9e41bc3cee01044,13,43),(0x39e5dff62424977ed5c308,14,14),(0x41d50ccfb9dba0bf8a370,14,21),(0x21b3e2cd6ee5bd5338de8,14,25),(0x29761f9c4c7bb10c7320e,14,43),(0x56e61b11ab32eac3003c,14,44),(0x16effb959a62996c86282,15,44),(0x363041526cf5700d5798e0,16,16),(0x3d4d880dbef1271320e530,16,22),(0x5d0ae91cf486d5d58bfa8,16,28),(0x45bf7bbc919f7c73fe58a4,16,31),(0xfeae006b40605f0eb1e64,16,32),(0xe770f362980e83645f52c,16,43),(0x148a72fd64fd3d95545350,16,44),(0x45f9e37786c151c30646e8,17,24),(0x79e0bb159904100681c962,17,45),(0x39ad767fef99e87c89ed1c,18,24),(0x1d5a92bc809ae66541f5e0,18,27),(0x11f008f210fd793249274c,18,29),(0x74aae7d83ce2b557c1e574,18,39),(0x8987d78180307801a6204,18,44),(0x1da9820dd11010251d804,19,29),(0x3bee820682a0253e17c102,19,45),(0x23ebc664eae7cbf4361b04,20,20),(0x358780308b802ac863eae0,20,21),(0x1ba73e1f4857a0a971fa20,20,22),(0x103363a89cd145de8fd68,20,47),(0x1185277733eac15ae0a44c,21,24),(0x121df6a9d65954ca4b34ac,21,25),(0x81d643ae605685d52a7cc,21,43),(0x736471ca9061d3a3df0de,21,47),(0x21eda1392abcf2914d8d2,22,41),(0x581a09cb7a92c7b5205cc,22,43),(0x3c55f3a0a9377407b3c734,22,46),(0x1698717ed5089d8362e03bc,23,34),(0x10632c9f021d369b6feca0,24,24),(0xeef8b42b5bc3b64331688,24,25),(0xa7e90414463d178a8e1e2,24,44),(0x23f84d08b4e544389a9092,25,37),(0xe75b31199a111447864e,25,38),(0x2999537a925810c7cb202,25,43),(0x19dbd4ff9744dd3ee391e6,25,48),(0xda54d1c7234fba33f9bf4,27,27),(0x918881e1ef6ecd70a74224,27,31),(0x8a5628d6d8095e04dadf8,27,40),(0x1879766ee77fab72dfe9404,27,45),(0x1a8070480378b2bc93eb164,28,36),(0x8fe69dba940c82a67bf348,28,45),(0x23f65fd9930bfe8832e0dc,29,29),(0xecd0c02c0706a13abdcac,29,31),(0x1958468f1e61820cda7ca8,29,33),(0xb3ca00d9a48e488c6de6,29,41),(0x62502c1d5fca26ace27a4,29,44),(0x20f09d087b8d623ffbfe62,29,46),(0xaa0ada1274bb6fcb3692fc,30,34),(0x75100cc8fca44a3ddfd3e6,30,45),(0xd45282e65089e376edd3ec,31,34),(0x35e80630ee8cf79e7e8acc,32,36),(0x37d3992acac593aa09ec30,32,47),(0x22e5ffc5f6032013e0b99c,34,40),(0xa9208418a684ef7c341e,35,41),(0x1514f492d6fa852a36934a,35,43),(0x3089ec36485b5b1a8bcad6,36,38),(0x4087a91bdee04d1886f8,38,43),(0x682664993425076580e9,40,40),(0x588a6839afb149ee264,40,41),(0x1824246b1b40b3779bd1db,40,42),(0xa9d482134be0779eaa90,40,43),(0x1e55c03b92678ec07f3a6,40,44),(0xef91745afb84643f2593a,41,48),(0x39a0db228cbde158fb4c,43,44),(0x29afa201dbb08659f00cd8,43,47),(0x1f4ba72c3faaaf34ee4f42,43,48),(0x413f484f17611dc92d92,44,44),(0x2dc878123236592855d637,44,46),(0x1244ac93822c2461bc0e33,44,48),(0x1d984f2176aa909e54966e8,45,45)]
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
theorem conclusion : AffineWireTree.Solves t85 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N85

namespace W113Vega13.C09.N86
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t86.length := ⟨by decide +kernel⟩
def p : Fin 14 → CachedRows.Data := ![⟨2,0x189265c3fc432575b4fd94,0x1100100111200,[.raw 2 0x17df57f 8 0x12f020b04012a02]⟩,⟨2,0x2fb9c35794dc57f380fb04,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12f02052c01fa230220021e021c681b041a360e020d028913]⟩,⟨2,0xcb4cf61309689a548c370,0x10110201100,[.raw 2 0x3dd7f5f 28 0x13002072c02de230420021e041a02160192130212480e040d02ed15]⟩,⟨2,0x13fd972d459059d810a508,0x20110101100,[.raw 2 0x3fd775f 23 0x13002012c2d230120131d011601130a0e010d5f0c3213]⟩,⟨2,0x1fb4cf7e0f20ec0c5d2d8,0x1121001010011,[.raw 2 0x177ddf5 23 0x12c2d230120131d011601130a0e010d5f0c3213013002]⟩,⟨2,0x54c78bef74f53af359508,0x100101211000,[.raw 2 0x37ddd7f 29 0x12d02052b01fa22021d021b021a0416361532140213040f320e028917]⟩,⟨2,0x970d712731c6ffe4e9524,0x110101020011,[.raw 2 0x35ddff5 39 0x192d042c012b02de24019623501d0a150a10280e01c813062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x4be2f73757a3a65ca250c,0x111011020011,[.raw 2 0x3575ff5 27 0x332c1a2909e2230a200a1e0a1c04881b141a02980d0aad13012f02]⟩,⟨2,0x119060e5384dcd63432224,0x100101121000,[.raw 2 0x37dd77f 27 0x12d023230322f032c022b32221e1d14190a180a140a103c0e4b17]⟩,⟨2,0x2e7293d099122443a14ec,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12a020c04012d02]⟩,⟨2,0x29477e0977e5aa97b5d870,0x1100101011002,[.raw 2 0x17ddd7f 8 0x12e02012a022204]⟩,⟨2,0x187fb6257de08f2e308934,0x121001010011,[.raw 2 0x377ddf5 31 0x42c01c3230220011e511d011c021a01160113290e020d01cd170130020c04]⟩,⟨2,0x392912f84ee52d4557170,0x111011000211,[.raw 2 0x3575ff5 25 0x52c01fa230220021e021c681b041a360e020d028913012f02]⟩,⟨2,0x8bc327dce6c0082abccf0,0x1011010020111,[.raw 2 0x1d77fd5 27 0x3230322f032c022b32221e1d14190a180a140a103c0e4b17012d02]⟩]
def pts : List (ProductTerm t86.length) := [(0x5440bacb3eda77a1287858,11,31),(0x4e6db5da80a13a7c03c1c,11,44),(0x6ab29399a3135f8943c8,13,43),(0xf16ea1864a5e09e2aa4c,13,44),(0x1d430d4e8e3290073c0578,14,14),(0x6baf6683c3600b1aa7848,14,20),(0x198eb84ad28889a3ad8580,14,22),(0x99d8093a7318ded35cd70,14,25),(0x1ff3840b03e84cb4f89dc,14,43),(0x5acf976740cf316a90c48,14,44),(0xc78b9dcd7bed6f6a1d7c0,14,46),(0x1e9f6160d01bd056c804,15,43),(0x7d0f9423a6736a8b2589c,15,46),(0x9399661e8d9f233553d90,16,16),(0x6077aabf95a6d72d0608,16,18),(0x17418e724ef91daa9650a0,16,22),(0x199cb8c6d916cfcc9a89b0,16,31),(0x2b583f91f602bb007c020,16,33),(0x35402e2d0943421fce274,16,43),(0x686b6bd4c04f2a2cfd87a,16,44),(0x6f6daf11f75b51f9446d8,16,46),(0x759f4e2d987e8c4ee1af0,17,19),(0x8be7a94155d7336dbf4b0,17,24),(0xd2c66bbb1f84b5e665710,18,19),(0x2432b706dcc109fecff20,18,24),(0x1afca7678f3bd712bd3f0,18,26),(0x3872502daae2b63b5497d0,18,27),(0x30d5a6e36cc1255e7dc48,18,30),(0x780a72bcc536d245145da,18,44),(0x13eef39ca36680c0a01fa8,19,19),(0x167cd24cd57ae73947c020,19,24),(0x68fd9b956843644068690,19,27),(0x132ca64c2b478396f1270,19,44),(0x98242b3148d0767b611b0,20,21),(0x1e212f9b20fe0d602db40,21,43),(0xaeae675439b3949848ed0,22,22),(0x7754bfff07e111b96f920,22,25),(0x23a7fd58352a7e2baa94,22,40),(0xcbe1f6e5da869887de74,22,41),(0x6e14e0480c9e5ce1a908,22,43),(0x1282c7e3020c10c123425c,22,46),(0x33b297f67c06e58a611e0,23,29),(0x2e1fefe98c41bb00aa33d0,23,34),(0x183e06da2a60082d23e28,23,35),(0x27d452c92296cc3edbc78,24,25),(0x291f14d0af54b54023970,24,26),(0x6f249211f748cc290583c8,24,35),(0x91c928d24785e9958620c,24,44),(0xbdff9e1640a2a496b80c0,24,45),(0x36a4339b57a79a43d184,25,40),(0x16d10fa8b4c0db70477b4,25,43),(0x270d2df0b624dc3e6e58c8,27,27),(0x4b118a9c1ee8884629305c,27,45),(0x46cb4c59022937e752c360,28,36),(0x182fecdbe5cf908f9c83b8,28,45),(0x110da12ab0da963d534640,29,29),(0x15ccbe5c53a2d9b4bf10e0,29,31),(0x86ded387a57481fa9b148,29,44),(0x259c717125d617db8800c,29,46),(0x1d1ff5db9ea9cd71fcadb0,30,34),(0x6fbbcbb8a670d9c3ad3b30,32,36),(0x1260e4371fd3c5ec534358,32,47),(0x2449d1aa1b53e8781d1e38,33,34),(0x111350208b64603531794,34,38),(0xf1c94451f197e33c8084a,34,44),(0xa9f8199f8b50174315cc,35,40),(0x5865d05aecdd291c4ab34,35,41),(0x9a942aecf4024fd9899ac,35,43),(0x60aa804f6ebccfdcbbd5c,36,38),(0x1e7454a73ccc7a425e598,38,48),(0x44f2509e37e01da7bf2c,40,43),(0x111350208b64603531794,41,42),(0x9466121e6d9b64405568,41,45),(0x88c5fe60138b52ad5d2,43,43),(0xd9f60ae765def5f9f9f,43,44),(0x7512f86a84545f0b6e4b4,43,47),(0x37bdfd42c7e3eafa96a4,44,44),(0x13d107ac9441278fd2ffa3,44,46)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t86 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N86

namespace W113Vega13.C09.N89
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t89
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t89.length := ⟨by decide +kernel⟩
def p : Fin 19 → CachedRows.Data := ![⟨2,0xa09897c93cc93665b7a2,0x102101010001,[.raw 2 0x37dddfd 27 0x13102052c01fa230220021e021a041668140211320e040d028915]⟩,⟨2,0x95dd349e2e1dd77cd1ca,0x100101211000,[.raw 2 0x37ddd7f 29 0x12d02052b01fa22021d021b021a0416361532140213040f320e028917]⟩,⟨2,0x2b4a0708f6741fb24238,0x101201010001,[.raw 2 0x377ddfd 25 0x13102052c01fa24042102190217341536143610020f028913]⟩,⟨2,0x2288ca33a1ddf2a8de1c,0x1100102111000,[.raw 2 0x17df57f 8 0x12d020c04012a02]⟩,⟨2,0x1146104f9ed944d2fcc2e,0x100102111000,[.raw 2 0x37df57f 8 0x12d02012a020c04]⟩,⟨2,0xa8227f9598ac009ea12c,0x111001020011,[.raw 2 0x357dff5 47 0x52f042c01be230420501d021a02160213280e020d01cd15192d042c012b02de2401962350180a150a10280e01c813]⟩,⟨2,0x2636cd9b63961c780e98,0x1101001210001,[.raw 2 0x177ddfd 10 0x1310223020c06012702]⟩,⟨2,0x301eba2bf257fbe1060c,0x110101020011,[.raw 2 0x35ddff5 39 0x192d042c012b02de24019623501d0a150a10280e01c813062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x12f694480cedbb1e510a4,0x1000120111100,[.raw 2 0x1fdf55f 26 0x192d042c012b02de2401962350180a150a10280e01c813012f02]⟩,⟨2,0x35a8d242d459c26c22a6,0x11012000111,[.raw 2 0x3d77fd5 8 0x12a02012d020c04]⟩,⟨2,0x140348eab7b1e8710b28,0x111021000011,[.raw 2 0x357dff5 26 0x12f02192d042c012b02de2401962350180a150a10280e01c813]⟩,⟨2,0x41ef1c9ba94311e1fa,0x1100100111002,[.raw 2 0x17df57f 8 0x12e022204012a02]⟩,⟨2,0x2ec33986dbdcfa8c52a2,0x1010010101112,[.raw 2 0x1df7757 29 0x192e082c022b058a2402de230a1f0196161e151e103c0e03a915013102]⟩,⟨2,0x133ef748ca5530ccf092,0x1010210101110,[.raw 2 0x1df7757 25 0x52c01fa24042102190217341536143610020f028913013102]⟩,⟨2,0x3557292b821dd45557f8,0x1011010200111,[.raw 2 0x1d77fd5 29 0x52b01fa22021d021b021a0416361532140213040f320e028917012d02]⟩,⟨2,0x34d324d23bce451dc7ae,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12a020c04012d02]⟩,⟨2,0x1a3eb14f03fe096dba14,0x110121000011,[.raw 2 0x35ddff5 21 0x12f022404062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x10b48871a66b38aec99c,0x10210101110,[.raw 2 0x3df7757 8 0x127020131020c04]⟩,⟨2,0x3d309eba0665743f9822,0x100101012001,[.raw 2 0x37dddfd 27 0x13002052c01fa230220021e021a041668140211320e040d028915]⟩]
def pts : List (ProductTerm t89.length) := [(0xfcd91742255097c10a60,1,32),(0x5c548c6155aa56597974,1,41),(0xc77b57cd17cbf1ccf5a,1,43),(0x7daff543c5b5ea272924,12,19),(0x190e327c0e2eff50e0f8,12,41),(0x34075f558464b8c9390c,12,43),(0x1bcf915533959bedad60,13,44),(0x1aafb6cf341fa4b04bb88,14,14),(0x65aa785490a2d4a96714,14,25),(0x7aec9dd06781fed8a46,14,40),(0x86bc5a2dba7214789cc,14,44),(0x1da2ffe00611e0e725e38,14,46),(0x469015110c3b09501430,16,16),(0x79b1d4e16469889b20c,16,21),(0xb664e58ecebdf569a818,16,22),(0x79e65b152e1c9d836810,16,33),(0x1938b7d6fba8fb1f0a38,16,44),(0x6920e66fe2420625c686,16,45),(0xc89cfc4cdaa7b083e8fc,16,46),(0x3bd2f1c43b14bf2942f84,16,48),(0x85f91de97180e63370c,17,17),(0x7db7b570732c7ff5ecfc,17,19),(0x2a323f9509f80ff697d4,17,24),(0x3af1635238282cbd05ec,17,25),(0xdc590a257e4703181b8,17,44),(0x9ac24044de56222306b6,17,45),(0x2655f926473dc8ff7bb4,18,34),(0x1921e34e918c5708152e,18,44),(0x1f65bc76604606e4e85f0,18,45),(0x3291d173a1101e59cee0,19,19),(0x1cff877c423fbfe4ae2b8,19,36),(0x2634eed577c554f4d84,19,43),(0x661d03ea57a7ebc5ee8,19,44),(0x9b6b79ab8bd1795c4b0,20,25),(0xf37070ac68c874ed36,20,43),(0x9a64da439687a7b64094,21,24),(0xa60eb7c857eb2d431b88,21,29),(0x6d8e7a4cf86e4987dd4,21,43),(0x9b72d0a895d4bb0a8e78,22,25),(0x250cc874e30f411d530b0,22,34),(0x11950b96de63e10ffa8e,22,43),(0x6092da20362d5d02a0e,22,44),(0x13ac8d6cecdc633dfeab4,23,34),(0x117362fd2e4e475ec46c4,23,49),(0x1284b491a924d22979940,24,24),(0x89ffceb8c08236bddb2c,24,46),(0x318c287ddac52de5af2,25,43),(0x3e6fddaa2c6d21020d230,26,36),(0xfe3cbbb5ad96b38ac24,26,44),(0x1a675c9c81c23cbaa37e,28,44),(0x55a558f4e2aab80de650,29,29),(0x1bff8e684d71acc3de454,29,36),(0x7632ce81a8eba1f86b6c,29,42),(0x6860429c48dd1185b040,30,45),(0x936c5842f860e90903d4,31,34),(0x2b679b873318b771abb6,31,45),(0x3291d173a1101e59cee0,32,33),(0x378d6a50f20e33ea3dcf4,32,36),(0x15ccc8d08d4b97d9fda,32,44),(0x11be291742aaf932c262c,33,36),(0x9bc3fbb59f49b92f2f98,35,40),(0x19aa8715f3f618b2f530,35,43),(0x117fb097a5e36945f0116,36,38),(0x4b1d61541c776f3aefbe,36,41),(0x6deeeb05bcfb3a82e160,36,43),(0x1569563d38aaae037994,38,48),(0x1ab93679a76e4c6bf2e3,40,49),(0x11c2199fdcf2acaa715,43,44),(0x344c14b0f2fac4e3ad4e,43,46),(0x6d6762f033b4c5ab45,44,44),(0x2c6321df6cd52edb37550,47,48),(0x8b44319d709f7cf1cea05,48,49)]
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
theorem conclusion : AffineWireTree.Solves t89 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N89

namespace W113Vega13.C09.N90
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t90
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t90.length := ⟨by decide +kernel⟩
def p : Fin 13 → CachedRows.Data := ![⟨2,0x21fcc2113509065a,0x1100102111000,[.raw 2 0x17df57f 8 0x12d020c04012a02]⟩,⟨2,0x43dad5017902d816,0x100102111000,[.raw 2 0x37df57f 8 0x12d02012a020c04]⟩,⟨2,0x2fa0c4667f4aa8b8,0x100101211000,[.raw 2 0x37ddd7f 29 0x12d02052b01fa22021d021b021a0416361532140213040f320e028917]⟩,⟨2,0x5c0f03dccf8c138c,0x110101020011,[.raw 2 0x35ddff5 38 0x1963101962d062b012902ac240a21781d3c0e02c511062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x16e7434d5f60de5c,0x111001020011,[.raw 2 0x357dff5 50 0x52f042c01be230420501d021a02160213280e020d01cd154631052e3c2d032b018c24041e02193a180211020f1a0e019617]⟩,⟨2,0xf4110810af1a346,0x11012000111,[.raw 2 0x3d77fd5 8 0x12a02012d020c04]⟩,⟨2,0x1941355b0c2b6ea2,0x101101012001,[.raw 2 0x375ddfd 8 0x130020904013102]⟩,⟨2,0x309db246273a3180,0x111021000011,[.raw 2 0x357dff5 29 0x12f024631052e3c2d032b018c24041e02193a180211020f1a0e019617]⟩,⟨2,0x10d345735fc3ba0e,0x1000110121100,[.raw 2 0x1fd775f 50 0x4631052e3c2d032b018c24041e02193a180211020f1a0e019617052f042c01be230420501d021a02160213280e020d01cd15]⟩,⟨2,0x525e27fb68e93cf6,0x1000120111100,[.raw 2 0x1fdf55f 29 0x4631052e3c2d032b018c24041e02193a180211020f1a0e019617012f02]⟩,⟨2,0x1ee45c1bcc72dc88,0x1011010200111,[.raw 2 0x1d77fd5 29 0x52b01fa22021d021b021a0416361532140213040f320e028917012d02]⟩,⟨2,0x26817284ae6b000,0x11010200111,[.raw 2 0x3d77fd5 10 0x12a022204012d020c04]⟩,⟨2,0x246079c15adb4b3e,0x1010010102110,[.raw 2 0x1df77d7 8 0x131020130020904]⟩]
def pts : List (ProductTerm t90.length) := [(0x1efe492f749812b4,11,22),(0x7013d9aa15c2a46c,12,19),(0x802382d644f2c3bc,12,25),(0x1b31ba8f6f9d66ac,12,43),(0x3ddfbd8cfdc9a9e,13,49),(0x4c1159a44da98c1c,14,14),(0x1b43a1593ca9a00,14,16),(0x28d6fa947c7ab60,14,19),(0x27361a4f0a4ad414,14,29),(0xa538766e288f68,14,44),(0x8b601594f7a7b38a,14,46),(0xbb90ad757f456a2,14,47),(0xfa7dcf7f129dc31a,14,48),(0x9ee8be477e69d7d0,14,49),(0x372e14aea63edd92,15,48),(0x1bec0a1f68a8ecac,16,16),(0xfa423adda4b780,16,32),(0xb8f3235824c6de72,16,48),(0x208fe3532bc0ab2f2,16,49),(0x133ad3ad503764b4,17,24),(0x72f6e6a78db94e4,17,36),(0x6b110c8041e28e58,17,45),(0xcbd4c940293f0114,18,34),(0xcf586f121e0b8a20,18,45),(0xbe2b30063503fdea,19,46),(0x661972733732c70,19,49),(0x89733139584f38c,20,24),(0x8bfbeb991727e290,20,36),(0x53819d7d86878f6,20,43),(0x4e11d984b5fdd658,20,45),(0x1bcafd783f01468c,21,24),(0x1932d6e6a22f3e0,21,25),(0x9bcc0d56a6ab64,21,44),(0x963d77763cc45664,22,34),(0x6f81c23627f1f72,22,43),(0x937c15c51dfb62bc,23,34),(0x7db1e1213bb2bb34,24,24),(0x64cb5b9a88bcf80,24,32),(0x5ea4600a3feb9a7c,24,36),(0x3f2fa7008393ed9e,24,48),(0x1b2dba2252ad5a8,25,43),(0xe1ae0309045bdb0,26,48),(0x8cd18253f213e652,27,48),(0x4b6d95bd8fa26a16,28,48),(0x76a6646c91773804,29,29),(0x18e3f57881d8bbc4,29,30),(0x64cb5b9a88bcf80,29,32),(0x133ad3ad503764b4,29,33),(0xeb12770921c636a4,29,36),(0xd9c3b0b75dbb130,29,42),(0x21fc70758dbe8688,29,45),(0x1e74973fa4c4d5b9c,29,49),(0x4bb14669e44c3d58,31,34),(0x16fa6a3467c60b80,32,34),(0x260d612d70565ede8,32,36),(0x1a3b3c1fef6c6f0,34,40),(0x2b10834aa443792,34,43),(0x27e8efe47b5a1ca2,34,44),(0x2b8c46e912a6fa06e,34,48),(0x167b4cd67ae0be82,35,41),(0x2967bf5928bd9a4a,35,44),(0x8cc88ccd335dbaa,35,46),(0x1abfbc15d6d824b8,36,38),(0x39ea60ff6a78ea00,36,43),(0x318afaa9eecfc74,36,44),(0x412b459c75643430,37,42),(0x1b214149bf8171e4,38,48),(0x1753b11802892c,40,43),(0x3ccd83cc66e87b3,41,42),(0x2f5bc13f4eedc1,43,43),(0xb2ab6e4947a2008,43,49),(0x2cf2bfaaf22c4368,44,46),(0xc91b1974025f9a,44,47),(0x168252db4acc1e4a,44,48),(0x980a21f4066ce,44,49),(0x1bf59d45c99e7cf4a,47,48)]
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
theorem conclusion : AffineWireTree.Solves t90 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N90

namespace W113Vega13.C09.N93
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t93
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t93.length := ⟨by decide +kernel⟩
def p : Fin 13 → CachedRows.Data := ![⟨2,0x131a114a13c99c58,0x1100102111000,[.raw 2 0x17df57f 10 0x130012e012d06012a02]⟩,⟨2,0x493bcc24be16f088,0x1010010002111,[.raw 2 0x1df7fd5 8 0x13202012d020904]⟩,⟨2,0x2b21cc7dbe0daf8e,0x100102111000,[.raw 2 0x37df57f 10 0x12d020130012e012a06]⟩,⟨2,0x15e2eac5ed0ab568,0x100101211000,[.raw 2 0x37ddd7f 25 0x12d020a30012b1e22021b02160815061402120210060e2d15]⟩,⟨2,0x2a0a5f26ea13910c,0x100101112000,[.raw 2 0x37dd5ff 8 0x12d020132020904]⟩,⟨2,0x4e00b7e956064ab4,0x111021000011,[.raw 2 0x357dff5 30 0x12f021932192d042c012b03c22401c8230a200a196e180a10320e029317]⟩,⟨2,0x32e74e09ae8c79ac,0x1000120111100,[.raw 2 0x1fdf55f 30 0x1932192d042c012b03c22401c8230a200a196e180a10320e029317012f02]⟩,⟨2,0x1c450468fc2c77a0,0x110101020011,[.raw 2 0x35ddff5 43 0x1932192d042c012b03c22401c8230a206e1d0a190a10320e029317062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x1af9ced4a8219e8a,0x1000110121100,[.raw 2 0x1fd775f 51 0x1932192d042c012b03c22401c8230a200a196e180a10320e029317052f042c01be230420501d021a02160213280e020d01cd15]⟩,⟨2,0x1ef82b42b427e96,0x1100102011001,[.raw 2 0x17dfd7d 10 0x12e020130012d012a06]⟩,⟨2,0x1c1e273ca4941da2,0x100101211001,[.raw 2 0x37ddd7d 8 0x12d020004013002]⟩,⟨2,0xc930b67af31abde,0x1001010121100,[.raw 2 0x1f7775f 43 0x62c012602ac230a1a78183c0e02c50d1932192d042c012b03c22401c8230a206e1d0a190a10320e029317]⟩,⟨2,0xf925df64da29944,0x111001020011,[.raw 2 0x357dff5 51 0x52f042c01be230420501d021a02160213280e020d01cd151932192d042c012b03c22401c8230a200a196e180a10320e029317]⟩]
def pts : List (ProductTerm t93.length) := [(0x2330c6b2acbb06d6c,12,19),(0x151dc999a218a7f8,14,14),(0x89c8e8a1e4d69810,14,46),(0x951e2fcedf4cf04,14,47),(0x14dcceb6d66994f0,16,20),(0x1356317b7b4e6524,16,29),(0x682eed5eb6f7730,16,30),(0x3ba5acb9261ec68,16,33),(0x332b7a13fbd19966,16,42),(0x11fe6c51a582b2688,16,45),(0x43419b42aece0ff2,16,49),(0x16b976a578cf0dbe0,16,50),(0x1047e034897a3af3c,17,36),(0xaaac9f69539ac3c,17,44),(0x53106c5a0588d40,18,44),(0x1df2b17a74fff6b2,18,45),(0x4b60135a954581f8,19,36),(0x54a4c722509a7bf2,19,48),(0x27a4a566710494f0,19,50),(0x4b84713ddf2f5e28,20,24),(0x1e332cf32d8c3734,20,34),(0x1b34f1e5bd1837eb8,20,36),(0xa6924cd826bd5fe,20,43),(0xb09c4fabb4373d2,20,45),(0x16da5f6078041e14,21,34),(0xfecdab1696bf93a,21,48),(0x136946d3aaf396818,22,34),(0xe675f51046735368,22,36),(0x42170cb092ef92d4,22,48),(0x4663a363cb947ce0,24,24),(0x15335ee1447f5b58,25,29),(0x951e2fcedf4cf04,25,34),(0x6eb571e1beef08e,25,43),(0x27a4a566710494f0,25,46),(0x6d236fc2e0cd2000,26,36),(0x55b7c556e915212,26,46),(0x1fd41ca4260c7d0,27,46),(0x6064d5d376b039b8,29,29),(0x315dd6527418230c,29,30),(0x15335ee1447f5b58,29,32),(0xdf05fe987babe530,29,35),(0x13e80ad2b0114c,29,43),(0x167f21ed33e79a,29,44),(0xb1083fb4b8766540,29,45),(0xade5a2df8a6c8b62,29,50),(0x1d335af374fcf4e38,32,36),(0x195f222d1521a70,32,44),(0x22c32b57947caab8,32,45),(0xaaf7c82f7ca86d0,33,36),(0xae215d953d2e7e8,33,48),(0x8dc5160fb32ff4a,34,40),(0xf88be4aa0044778,34,43),(0x1e2041062ced4282,34,44),(0x22d3791dd9094c8,35,41),(0xd79ca145f6b64d4,35,44),(0x484f0de31e92dcf8,36,43),(0x631b9d801a8b7458,37,42),(0x61596f3e1374b96,38,45),(0x148522b48b9bc394b,39,48),(0x888a19210faf03,40,43),(0x1717870b7d473fea,40,45),(0xadc34d9ee260c26,41,45),(0x92a3fe5bece85c6,41,50),(0x40a4c6a6d21d51,43,43),(0x53a7db17b01ef7,43,44),(0x766aa728334d8d,43,46),(0x1d6926f0d0d9c5c9,43,50),(0x53ac299f177e4,44,44),(0x46819e504d64ad3,44,46),(0x4cad467fe415aaf,44,48),(0x18d7a6d80f42916c,44,50),(0x1b3dea791c49344a0,46,49),(0x22ffa663c39d8f632,47,50),(0x16322b378ff569994,48,50)]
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
theorem conclusion : AffineWireTree.Solves t93 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N93

namespace W113Vega13.C09.N94
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t94
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t94.length := ⟨by decide +kernel⟩
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1330cda783ea59b0d1c,0x100102111000,[.raw 2 0x37df57f 10 0x12d020130012e012a06]⟩,⟨2,0x4484181849fb447b2,0x1100102111000,[.raw 2 0x17df57f 10 0x130012e012d06012a02]⟩,⟨2,0xd9b1962db989951d6,0x100101211000,[.raw 2 0x37ddd7f 25 0x12d020a30012b1e22021b02160815061402120210060e2d15]⟩,⟨2,0x73dc30d6e34409db14,0x2100101011001,[.raw 2 0x37ddd7d 6 0x12e02013002]⟩,⟨2,0x2557e2bdd1ac67d4a0,0x1100101011002,[.raw 2 0x17ddd7f 8 0x12e02012a022204]⟩,⟨2,0x19dac1b42bea90ee1e,0x101101210000,[.raw 2 0x375ddff 28 0x132021931192e042c012b02ac2401962346161e151410140e01e115]⟩,⟨2,0x32b374fd50e44dd59a,0x1200101011001,[.raw 2 0x1fddd7d 10 0x12e0201320131013006]⟩,⟨2,0x2b7507e8a94e52da2c,0x1001010121100,[.raw 2 0x1f7775f 39 0x62c012602ac230a1a78183c0e02c50d192d042c012b02de24019623501d0a150a10280e01c813]⟩,⟨2,0xb10d49a446bb949ab8,0x1000120111100,[.raw 2 0x1fdf55f 26 0x192d042c012b02de2401962350180a150a10280e01c813012f02]⟩,⟨2,0x35a75442fee9275590,0x1010010201111,[.raw 2 0x1df7f55 28 0x1931192e042c012b02ac2401962346161e151410140e01e115013202]⟩,⟨2,0x4ed25723f6066e1958,0x110101020011,[.raw 2 0x35ddff5 39 0x192d042c012b02de24019623501d0a150a10280e01c813062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x16622e030daa1be084,0x11010200111,[.raw 2 0x3d77fd5 12 0x12a0222040130012e012d06]⟩,⟨2,0x4ff6d34cf3f447834,0x111001020011,[.raw 2 0x357dff5 47 0x52f042c01be230420501d021a02160213280e020d01cd15192d042c012b02de2401962350180a150a10280e01c813]⟩,⟨2,0x6918102f1806351630,0x111021000011,[.raw 2 0x357dff5 26 0x12f02192d042c012b02de2401962350180a150a10280e01c813]⟩]
def pts : List (ProductTerm t94.length) := [(0x1f2864043e8ac1e74e8,12,19),(0xe54eefa46fa9e545d4,14,14),(0x7d0cf8eba83b6461d8,14,29),(0x24f45fd7b1f0fbe0d6e,14,46),(0xffcfc4b52e7387bcc,14,47),(0xec33d6e17d10a7664,15,44),(0xba6113581acd67c4dc,16,20),(0x1a17dc8bb8ea720a76c,16,22),(0x57326a0225a9b17208,16,29),(0x5d00a49fd7a65394ac,16,31),(0x1e7cfbe3b62f5902da,16,44),(0x13bc338678ca11565c6,16,45),(0x187dbf87869cfd36b48,16,46),(0x15f12e310f3a8fbb32,16,49),(0x398ebf7590d9fe8a78,17,24),(0x6fee87a6d44c1c2ac,17,44),(0xc1355a536968147366,17,50),(0xaf16465072cfca6900,18,34),(0x1ba7ed967f762551c4,18,44),(0x4250cd96927015d1a6,18,46),(0x241fedfe1c7c9353c62,18,50),(0x3698858cf776861ff74,19,36),(0x1b9b4b37efbbc1b15c,19,44),(0x30488e1b3507cf590,19,48),(0xac4e21db06c85a0f8e,19,50),(0x7440b5e126220aa570,20,36),(0x948c6b85e6826a632,20,43),(0xd9e7117ea1f9cd2688,20,48),(0x57326a0225a9b17208,21,29),(0x1e7e3de8d523c132758,21,34),(0x6c45b6681d31f9884,21,43),(0x8cb5c72d97b56075b4,21,48),(0x343f67af1d03cf5f8,21,50),(0x2844bf74bd9af733ea,22,43),(0x4181cf486b58981ce8,22,48),(0xe8a216abcb45f878bc,22,50),(0x91606b360b05491a08,24,24),(0x163cc8b5a4e6e89bbc8,24,36),(0x7ec691cfdcbabb0d8,25,43),(0xffcfc4b52e7387bcc,25,48),(0x1301852d0637b5715c,26,46),(0x5ff68373f3c56a9c42,26,50),(0xe9a65a5b1cb2dcc98,27,44),(0x37fee3260692ea7620,28,36),(0xcd80dc9d7eab73af8,28,44),(0x339e6dd74148c332f0,29,29),(0x398ebf7590d9fe8a78,29,33),(0x1950f118387c1a81b40,29,35),(0x524181f89a6d7e7a0,29,44),(0x7ffb95221002e45544,29,45),(0x5739dc117457f12418,30,34),(0x33c02ddf158010c1dda,31,50),(0x158ffc3dcad70f38550,32,36),(0x539f71caad0d3653938,33,36),(0x274b807d38fb23a4c,33,44),(0x3b124eb03e3e77bc9e,33,50),(0xa97cb2e947f21218bfa,34,45),(0x7e134f5209907b4cf2,36,38),(0x173892331ee67ed654,36,41),(0x6535d124db6418feae,36,43),(0x5f99a365e9b02cc8c8,39,50),(0xcad74fb2fac45e7c,40,43),(0x1ad3aa217f7493aac8,40,45),(0x47d044e569bacdb9,43,43),(0xced2e0c7719c4334,43,44),(0x34658d2b7bf1afc147,43,46),(0x5bd6a293f31a15f245,43,48),(0x28dfebf23750c9472,44,44),(0x290a94bd1e4b5f2cd3c,46,49),(0x22b01e2b600b8b09d31,49,49)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t94 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N94

namespace W113Vega13.C09.N95
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t95
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t95.length := ⟨by decide +kernel⟩
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3dbb5bb57e49e014c0,0x1100102111000,[.raw 2 0x17df57f 26 0x5f315f2e5f2d022c5a230220021902122810140e01c315012a02]⟩,⟨2,0x6655ecc60068104398,0x100102111000,[.raw 2 0x37df57f 27 0x12d024b31192e042c012b642a019624141614151414500e01e115]⟩,⟨2,0x9dfa8a1acf83eeb444,0x1000120111100,[.raw 2 0x1fdf55f 26 0x192d042c012b02de2401962350180a150a10280e01c813012f02]⟩,⟨2,0x36c0a9825d98177974,0x1001101210000,[.raw 2 0x1f5ddff 26 0x13102042c012b01c823039022501f0a1e0a16280e320b01e113]⟩,⟨2,0x1bb2639a2a22104178,0x100101211000,[.raw 2 0x37ddd7f 25 0x12d020f312330022b1e220a1b10160a1504120a10060e5a15]⟩,⟨2,0x574410da50a866d328,0x1100101011002,[.raw 2 0x17ddd7f 8 0x12e02012a022204]⟩,⟨2,0x36a67c16938e3624c8,0x1001010121100,[.raw 2 0x1f7775f 39 0x62c012602ac230a1a78183c0e02c50d192d042c012b02de24019623501d0a150a10280e01c813]⟩,⟨2,0x22698bcd7dd77cb7a0,0x111021000011,[.raw 2 0x357dff5 26 0x12f02192d042c012b02de2401962350180a150a10280e01c813]⟩,⟨2,0x3e700068e0c5546a38,0x110101020011,[.raw 2 0x35ddff5 39 0x192d042c012b02de24019623501d0a150a10280e01c813062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x1ea74a1f4e3938ed14,0x1001020111100,[.raw 2 0x1f7f55f 21 0x62c012602ac230a1a78183c0e02c50d012f022404]⟩,⟨2,0x287b1a35c7c95401f8,0x1011012000111,[.raw 2 0x1d77fd5 27 0x4b31192e042c012b642a019624141614151414500e01e115012d02]⟩,⟨2,0xf91cf00fe125b6338,0x110010201111,[.raw 2 0x35f7f55 26 0x42c012b01c823039022501f0a1e0a16280e320b01e113013102]⟩]
def pts : List (ProductTerm t95.length) := [(0x618e524c8b25bb8fc,1,43),(0x4411c1024fa2f1bda68,11,22),(0x285c3a89defdd4c921c,11,46),(0xdf0400ded11bdc190,12,43),(0x3f09b236a690d0aee64,12,48),(0xfaa783c394c71946,13,44),(0x3d9a5df769b630b590,13,46),(0xf8a563deb78fb50fe,14,44),(0x967736a591df417674,14,46),(0x7ed409bf538d7bb40,16,16),(0x63c91145e55e275cf0,16,19),(0x11be77442359ccb67b8,16,22),(0x14ed846be02280f918,16,29),(0xc988a0d235dc13150,16,32),(0x1e0f8ff201726a4b90,16,33),(0x19c3d28e751a73cccb8,16,34),(0x36226e6bf6c52652fc,16,44),(0xa26ea57d5734d8b2b4,16,46),(0x2731c919009995ad9c,16,49),(0xaf430480eea296fd8,17,24),(0xb57f2430ef5f1585c8,17,36),(0xd33ad3569aff7b714,17,46),(0x2274d33422c03a7c5e0,18,34),(0x1b80231b9d953d11e0,18,44),(0xfe70631da1753d52,19,44),(0x3e473c03f8496d8ce0,19,46),(0x92e99f8a0c1646cc24,19,49),(0x388ddef38acb8e953f8,20,36),(0x454616c3548b269f4,20,43),(0x15c8222c887de51c9a4,20,45),(0x1b308fe6cf5b79ca5d8,21,34),(0x12f4dbb6bfe7d5af4bc,21,49),(0x17b2cacc3aee71c070,22,34),(0x1e3ad9e41a275c3840,22,43),(0x157fbf9529dbb809cc,22,44),(0x9c10b3d9b7f493655c,22,47),(0x1c7db5e4b53b68c0b88,22,49),(0xe5e209a9fee4d6df8,23,34),(0x8e76cf0c95cbb2f560,24,24),(0xd5800c24943879ccc0,24,36),(0x18724954dde09159e5c,24,45),(0x1c0459aed6402fa8e8,24,46),(0x50224f90a4a1235e4,25,43),(0x207643f136b6dc1618,28,45),(0x50c1f9aa43f138b8c8,29,29),(0xaf430480eea296fd8,29,33),(0x11041b07d5a1e5deb18,29,35),(0x2e5443277cacbdfc98,29,36),(0x837ce85ac8bcb3ae2,29,44),(0x22a356ac891810745c0,29,45),(0x1d249ed327bbb5317a8,30,34),(0x68a3961b60ac84dd78,32,34),(0x3460f9c47efd635f5e0,32,36),(0x41b99c9b6d854512a,32,44),(0x6c958811d71104f2c,32,49),(0x111b0f01197e26c7188,33,36),(0x299d5840e29528af50,33,49),(0x51b0ccb0e011ae6ac,34,40),(0x383d05ea5f2e59a8b0,34,43),(0xb404bcdd52758d354,35,44),(0xbef60159bc022fb678,35,47),(0x6a81896abb759eaa0,36,38),(0x9b61c56ed49c4f11c,36,41),(0x4c12af49054e17b81c,36,43),(0x2fb4c01e02841bf14,40,45),(0x3961fa46db71f6243,43,44),(0x1324238f0f01dd68ec,43,46),(0x25189f0cbc096e0916,43,49),(0x1ae86e184649304fc,44,44),(0x1724db0f433e77e5,44,46),(0x45de34a16455d9c91c,44,49),(0x47f571c34d719f3a14e,45,45),(0x2b31ec66e61f11fd374,45,46),(0xe0d34a28f5274393c6,48,48),(0x88d616d272d08fd2c6,48,49),(0xd7aaa474177442db24,49,49)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 1
def width : ℕ := 95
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
theorem conclusion : AffineWireTree.Solves t95 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N95

namespace W113Vega13.C09.N100
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t100.length := ⟨by decide +kernel⟩
def p : Fin 14 → CachedRows.Data := ![⟨2,0xc0c28884c946fa7899c,0x100102111000,[.raw 2 0x37df57f 8 0x12d02012a020c04]⟩,⟨2,0xd4414c7c49f0e71b66a,0x200101111000,[.raw 2 0x3fdd57f 12 0x12d0201320131012e020c08]⟩,⟨2,0x18a6b7788f00f427581c,0x1102101010001,[.raw 2 0x17dddfd 8 0x13202012e020304]⟩,⟨2,0x9442b23ac12bab6c2f8,0x1101101020001,[.raw 2 0x175dffd 35 0x1320205a32e292c0e2b322478210a2001821e018219018215018c10780f0a0e07e819]⟩,⟨2,0x18e7cc516babb26f008,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12a020c04012d02]⟩,⟨2,0x1d4e6a038eceb524842,0x1211010000111,[.raw 2 0x1d77fd5 12 0x1320131012e020c08012d02]⟩,⟨2,0x1046b4126845e7c8b722,0x100101121000,[.raw 2 0x37dd77f 34 0x12d0201962e102c132b01962401821d01821864151e14641001be0e02ac0c03db17]⟩,⟨2,0xf00cdce7dcef25edcc,0x1001010121100,[.raw 2 0x1f7775f 39 0x62c012602ac230a1a78183c0e02c50d192d042c012b02de24019623501d0a150a10280e01c813]⟩,⟨2,0x4d76711274cfadbb650,0x110101020011,[.raw 2 0x35ddff5 39 0x192d042c012b02de24019623501d0a150a10280e01c813062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0xa3c44ee8ba5baf0cbd8,0x11010200111,[.raw 2 0x3d77fd5 10 0x12e020004012d020c04]⟩,⟨2,0x813fc5adf3d42a23600,0x1000110121100,[.raw 2 0x1fd775f 53 0x192d042c012b02de2401962350180a150a10280e01c813192e182c012b089a230a200a1e03b81d0a1c0a16141301f00e0a0d08fe19]⟩,⟨2,0x7cfda3f08058f088292,0x210110001110,[.raw 2 0x3dd7f57 8 0x130020132022304]⟩,⟨2,0xb9c26eaa5c3f852f42,0x12010101110,[.raw 2 0x3df7757 8 0x12e020304013202]⟩,⟨2,0x79ae68fb1c4962a772,0x10010121110,[.raw 2 0x3df7757 35 0x5a32e292c0e2b322478210a2001821e018219018215018c10780f0a0e07e819013202]⟩]
def pts : List (ProductTerm t100.length) := [(0x68e5ac2afe945014a6,2,38),(0x1eaa88e961b0c9a16c8,13,14),(0x1155b93b12b51827971,13,43),(0x377c98dc2b9b3c8ad9d8,14,14),(0x1a13496c10f1f0393f34,14,20),(0x2a4564cf8c2263922b14,14,24),(0x18caac0cf2a4a7e2e7dc,14,27),(0xadd391ed041bf052128,14,29),(0xbaf0477263ee7a54a74,14,31),(0x83f98385950a0f4a684,14,33),(0x24f5f9129e8e9a9c2d2,14,43),(0x36842af1f5b67e3ad66,14,44),(0x1927f585915947ea95a,15,44),(0x1fa4eecae38ee4664fc,16,16),(0x161d8ada7f7e4406a60,16,20),(0x1fa4eecae38ee4664fc,16,21),(0x76737391e4998897f2c,16,22),(0x2b6fe93b2358cd64e02,16,43),(0xd1cb5855fd28a0294c,17,17),(0x900d5551fabba04114,17,24),(0xd1cb5855fd28a0294c,17,25),(0x205074dd2d4a447e2f42,17,45),(0x2bcfaed0879bdb87180,18,18),(0x2700e64cc0db020b4a2,18,43),(0x161d8ada7f7e4406a60,19,29),(0x79dbd53f313f3fe087,19,43),(0x454631a94f003ea20,19,44),(0x13a56b49cabf051c25f8,20,35),(0x6f4c60640c7269f29,20,43),(0x22ebfb3e238cc07a55f4,20,46),(0x161d8ada7f7e4406a60,21,29),(0x2dff07aaa3a0192a792,21,43),(0x57cea831fbbabb5ea926,21,46),(0x699a419365a09847b2c,22,22),(0xcbf7ecd412dfd8cf62,22,40),(0x672bfb1c7fb644e3ce,22,43),(0x14f5d4c8d4a723b835c,22,44),(0x4067d6964974fa9f3af8,23,46),(0xedf4f12d0b772128140,24,24),(0x161d8ada7f7e4406a60,24,25),(0x16f926825cd2fdce68d8,24,45),(0x1063364c8072e2ab9c,24,46),(0x3970481377d0f363ec0,25,27),(0x3f677df494bc5fbb5f48,26,36),(0x6de2f03c13161b5165,26,43),(0x3bfe4df87b7fbae9044,26,44),(0x433026b65bb7b627e3e4,27,36),(0x1a439d19daaed7c0e5c,27,44),(0x6443697fe350607cd8d0,27,45),(0x3573cb90a6ab776121e,27,50),(0x1f853b02124f0b1011e,28,44),(0xb75b8d1641f02f4c898,29,29),(0x895374a67a09aff462,29,44),(0x14a0261f1177f674323,30,43),(0x1cf4e96d7a2af1392b92,30,48),(0x16fa12f455343004a34,31,43),(0x6ed0ee633bfc07735a2,31,48),(0x89e3028c0a6c0a2022,32,44),(0x673eeebb16ee37bc8ea0,33,36),(0xbdd4ff57673bc86013,33,43),(0x4c74cf22495e3ded3e28,33,46),(0xf67659817fec9caf996,33,50),(0x13a2d4aab6774e1f4d0,35,40),(0x17644e73c0c44503e0b4,36,38),(0x260b89e450a8a4664da,36,41),(0x13d66a80197587893bf,38,42),(0x162b8bfe65f40d501e,38,44),(0x12c6860751afcdaa7b9,38,45),(0x13db2b2b83566837efb,38,46),(0x645ee5cffb55a97f53,38,50),(0x22b8f9a912ff154f6d2,40,47),(0x13d66a80197587893bf,40,49),(0x943fe8b606d5266e03,40,50),(0x171d97e1716a2a09e12,41,42),(0xab68488d05cc238fa,41,44),(0x133be64a944c3514fc,43,44),(0xbd3e15de9bd262b656,44,46)]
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
theorem conclusion : AffineWireTree.Solves t100 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N100

namespace W113Vega13.C09.N103
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t103.length := ⟨by decide +kernel⟩
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2c4c9e443a05187503732,0x1010010002111,[.raw 2 0x1df7fd5 8 0x13302012d020904]⟩,⟨2,0xf2dbd983c171ba5ad3da,0x11010002111,[.raw 2 0x3d77fd5 12 0x133012f012e06012d020c04]⟩,⟨2,0x4087764e910239ae78ac,0x11012000111,[.raw 2 0x3d77fd5 8 0x12a02012d020c04]⟩,⟨2,0x25e4558f9c21fed8862a2,0x10010102110,[.raw 2 0x3df77d7 8 0x13202012f020c04]⟩,⟨2,0x26274d533f453fd21a8fe,0x100102111000,[.raw 2 0x37df57f 8 0x12d02012a020c04]⟩,⟨2,0x62e4bf18c41b2f71abf0,0x1100102111000,[.raw 2 0x17df57f 8 0x12d020c04012a02]⟩,⟨2,0x294e5897d1fc7a0302644,0x101101012001,[.raw 2 0x375ddfd 8 0x12f020132020c04]⟩,⟨2,0x15a703138aed1765b82a0,0x1100101112000,[.raw 2 0x17dd5ff 12 0x12d020c040133012f012e06]⟩,⟨2,0x1bc06eb74582a9209d47a,0x11010200111,[.raw 2 0x3d77fd5 10 0x12a022204012d020c04]⟩,⟨2,0xeb519b97fad51e00d598,0x111021000011,[.raw 2 0x357dff5 27 0x134020904193405331932012b3c24021916180c11020f280c3c15]⟩,⟨2,0x42cf1dcfddd049e85c3a2,0x110021000011,[.raw 2 0x35fdff5 23 0x1340201260521051b0a1a2018051705140513050f6913]⟩,⟨2,0xc96e523320aefbd68d22,0x1120111100,[.raw 2 0x3f5f55f 31 0x1c82f01e12e192d012c092b5a1e0a1c141b0a1a01c81803f4150134020c04]⟩,⟨2,0x159ca5e7ef03ee31e2afc,0x1000110121100,[.raw 2 0x1fd775f 52 0x193405331932012b3c24021916180c11020f280c3c1532344b2e222c012b0a94231e2004ba1d141c1416321302ca0e0a0d0c8e19]⟩,⟨2,0x7932cd9af6c2b6f0af6c,0x100121011001,[.raw 2 0x37ddd7d 35 0x7b63401e12f322d092c0b2b03c22401821f02b6186e125a11140d068717012e020c04]⟩,⟨2,0x16ff8472c71468d154a74,0x1000120111100,[.raw 2 0x1fdf55f 27 0x193405331932012b3c24021916180c11020f280c3c150134020904]⟩,⟨2,0x193e8ffc5085c260e8dbe,0x110101020011,[.raw 2 0x35ddff5 46 0x4b343233192e032c022b01fa242820501d0a191e130a10140e320c02931b062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x6c038f296f0dd9284938,0x111001020011,[.raw 2 0x357dff5 52 0x32344b2e222c012b0a94231e2004ba1d141c1416321302ca0e0a0d0c8e19193405331932012b3c24021916180c11020f280c3c15]⟩,⟨2,0x1cfb0475b6eb0d567ce7e,0x1001010121100,[.raw 2 0x1f7775f 46 0x62c012602ac230a1a78183c0e02c50d4b343233192e032c022b01fa242820501d0a191e130a10140e320c02931b]⟩]
def pts : List (ProductTerm t103.length) := [(0x449a59d92ce290261471c,13,51),(0x3025caf03233481e06630,14,14),(0x166c1104907b471f31cf4,14,21),(0x5eb8c6376d0cbacf490c,14,44),(0x8440185df626993d60026,14,52),(0xf85a25efab90127a3bc,15,43),(0x4c23de1188a0d5de778c,16,16),(0x9869445d7d39cf0ce7dc,16,19),(0x1527e4167643b089fc230,16,33),(0xd68135321e71a841a392e,16,50),(0xbccc969072f295a5a2d54,16,51),(0x3628caebd8172c0b8de0,17,32),(0x13cfa44205f426a5e0a8,17,38),(0x2921b7f6710adfab9aa6,17,44),(0x29cfb03efeccdd3deb72,18,40),(0xb7def9072fcaaa268f4,19,29),(0x54c57c7701b72fd00ca,19,41),(0x11e4d02f78b157bd50124,19,52),(0x49717481af34f2a63100,20,20),(0x33ab5000fda6e8cd1fd6c,20,24),(0x72ac293647b5fb7292d8,20,43),(0xa5284fa08549e0e4518fe,20,46),(0x10ca4dc226987efea43b8,21,24),(0x2f6b64ac752640ab13938,21,29),(0x10599b95b5d3e3c33ea,21,43),(0x17af6ddf07168b386eec,21,48),(0x1027a760e4ac2c56061a0,22,24),(0xb0e86a05854d493110d0,22,43),(0xec536aac618fb025b428,22,48),(0x9cc6b31223f7869d8ad0,23,24),(0x14d547a999cf716e777e4,23,34),(0x1c9a73697f6890ba74f6,23,43),(0x50f2bc43dbcdc2377f97c,23,46),(0x431a34aeaa83e6165f558,24,24),(0x3896ad114d239bb6b310,24,43),(0x1cbad6e91f77aa960662,25,37),(0x233ad3039d0c92e4b086,25,43),(0x5858d31257ad9d174ef98,26,36),(0x1c4b5065fc3f527db576,26,43),(0x2050a54c70931465ab2ae,26,51),(0x500640ba78c731c92e34c,26,52),(0x3f5ebed506774a2425206,27,51),(0x17b0862e388ebaa253c8c,27,52),(0x9534854ab7a37dc98d806,28,52),(0x4666967d8a5598e1149a4,29,29),(0x1127d142bc8274ec26e20,29,33),(0x35714e12dd4ef1b098c8,29,44),(0x577ecb7629a2f144c1ccc,29,50),(0x1dfa164ef6591355caa0,30,43),(0x2d461ab18abbcdf507ba4,31,46),(0xb7def9072fcaaa268f4,32,32),(0x860b8fb1491e495560c10,32,36),(0x17861fd265a2e2972898,32,43),(0x2d6e6544edf9c4be7520,32,44),(0x99a96eb94023684be132,32,48),(0x10573ab90ef4093a24c81c,33,36),(0xc0dba91fdb294348ef74,33,52),(0x33381d6b84e0f4c87b5e,34,40),(0x792c3826170faa9d6e74,34,41),(0x138526b9bbf367b6aec68,34,44),(0x1eee94662ccfe201b6ed0,36,38),(0x17d86cc247747582ea2e,36,41),(0xc38cb91653e39698f,38,44),(0x13364504f711182de6452,38,45),(0xf33a54bd155ea2250bb,40,45),(0xed10d41a4cb68206c166,40,47),(0x3252b7caef5c564aa1d,41,43),(0x1879b375b4d358144b,41,46),(0x91c10abee131d22dc902,41,51),(0x2abb12b82ac3be7e32a,43,43),(0x51d4e2214813b5a85ed,43,44),(0x1c609c8ad55fa918897,44,44),(0x45d8bed5350f0c10d34b,44,47),(0xb9bc22809393a37b7819,44,51)]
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
theorem conclusion : AffineWireTree.Solves t103 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N103

namespace W113Vega13.C09.N105
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t105.length := ⟨by decide +kernel⟩
def p : Fin 18 → CachedRows.Data := ![⟨2,0x15e396aae95d85f0d3700,0x1100100111200,[.raw 2 0x17df57f 8 0x135020c04012a02]⟩,⟨2,0x872f04738365576fadb0,0x100100111200,[.raw 2 0x37df57f 8 0x13502012a020c04]⟩,⟨2,0x14e7d289829e2289044f0,0x100102111000,[.raw 2 0x37df57f 8 0x12d02012a020c04]⟩,⟨2,0x134dc9f3ac6ab3ca1c30,0x100101211000,[.raw 2 0x37ddd7f 30 0x12d020a340f2e042b0a257822021b0a1620151a14041308101e0e01af19]⟩,⟨2,0x17d62f6b714bebceead80,0x1010010002111,[.raw 2 0x1df7fd5 8 0x13302012d020904]⟩,⟨2,0x400870c242b4a94ad140,0x11012000111,[.raw 2 0x3d77fd5 8 0x12a02012d020c04]⟩,⟨2,0x2d8114e98e288fe5bd00,0x1101101012001,[.raw 2 0x175ddfd 8 0x12f020c04013202]⟩,⟨2,0x68f7c2b96bc669418d40,0x101101012001,[.raw 2 0x375ddfd 8 0x12f020132020c04]⟩,⟨2,0x2f4d2759adf370b7ba60,0x11010002111,[.raw 2 0x3d77fd5 12 0x133012f012e06012d020c04]⟩,⟨2,0xfc661feaea4873523690,0x1000110121100,[.raw 2 0x1fd775f 49 0x19351933012c012601962432230a191e180a0e64133232192e182c012b07e8230a2003ae1d141c1e1301fa0e0a0d08fe17]⟩,⟨2,0x49a25a6d148131241240,0x1102101011001,[.raw 2 0x17ddd7d 8 0x12f020c04012e02]⟩,⟨2,0x39fc8e96ab342b290ca0,0x102101011001,[.raw 2 0x37ddd7d 8 0x12f02012e020c04]⟩,⟨2,0x88a644a26b5e516de80,0x100101211001,[.raw 2 0x37ddd7d 10 0x12d020004012e020c04]⟩,⟨2,0x201809e67662f41ee470,0x110101020011,[.raw 2 0x35ddff5 45 0x19331932192d042c012b03f42401c8230a206e1d0a13320e0a0d02ac19062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x9860309d225ef95b8e20,0x10010102110,[.raw 2 0x3df77d7 8 0x13202012f020c04]⟩,⟨2,0xa2789db42b6fc5469c40,0x111001020011,[.raw 2 0x357dff5 49 0x3232192e182c012b07e8230a2003ae1d141c1e1301fa0e0a0d08fe1719351933012c012601962432230a191e180a0e6413]⟩,⟨2,0x1452f5178158a1dcfd90,0x10210100110,[.raw 2 0x3df77d7 10 0x12e022404012f020c04]⟩,⟨2,0x67ae812d5473c29133a0,0x11011020011,[.raw 2 0x3d75ff5 13 0x12c192a012919070135020c04]⟩]
def pts : List (ProductTerm t105.length) := [(0x80d432fa52b61c7c0f4,13,13),(0x16a3b2c6046560bfe31cc,13,14),(0x2eabcb41104a7386279d0,13,51),(0xa34383b443578338fa80,14,19),(0x36e363d4e454a8658acc0,14,24),(0x1608d50dd9a1edf104e,14,41),(0x21ccd6134fc7c2b0b376,14,44),(0x116d171063dcc43fe6c50,14,47),(0x1ebe348214d9813075cf0,14,48),(0x3a58c0ef08a3512f39c0,15,48),(0xbdca7da82f32ac8680,16,16),(0x36e3752c43c22f7772ac0,16,36),(0x1a568bbf2ab62a7db1a0,16,43),(0x33e75fc3a22b34593270,16,44),(0xee8f1069a11d56edef60,16,48),(0xc4f566e57b4f9ee7b60,17,44),(0x2d0461fe15c8508ae200,18,23),(0x127667064b50be35bd80,18,24),(0x32bcf2f5e728376fe540,18,44),(0x19c818e06bb8ee28b0c0,19,25),(0xdefc77e3f02f976650,19,44),(0xe0a8d994ad336abb02e0,20,25),(0x7ec948b23f267c0e360,20,43),(0xeb5e9bb3f2c3957ea730,20,45),(0x54b6544ef49b04faceb70,20,46),(0x1f7f17b18accc7b0c260,20,50),(0x28db657bb4538dd1860,22,25),(0xeb738604f36f7f7874,22,44),(0x46abbbcea96cf2465d40,22,51),(0x2cb97a3ab49ac116d0b80,23,34),(0x1fbedcdbe59c91892ba00,24,24),(0x54590910c4e55753b3b70,24,45),(0x100a1ecdd3bb11968c900,24,53),(0x13343e900ba74441dc20,25,25),(0xa772ca3966dbe664540,25,40),(0x168d78250677f60e0,25,41),(0x28802beb77ad4f814550,25,43),(0x211da823c1b84057d400,25,51),(0x91353ac8d7314ab726320,26,36),(0x56449ab06f43ea54d7500,28,36),(0x40977b3cc7286ed62fc0,28,37),(0x16ecb82bcb2c5fc9ad860,29,29),(0x173d57918798c87d3fe0,29,44),(0x2a52959ee6e528662bb90,29,45),(0xeb0f70beadd2322fb8e0,30,36),(0x172b290a857f0e893bd00,31,34),(0x3a12a9948c1080d57a620,31,48),(0x469daef4c55dfbd09c640,32,36),(0x249269bba1fc80778d00,32,37),(0x8903a68468052d2e700,34,38),(0x640719c1b96c4c4170e0,34,43),(0x1350338761eb87647595c,34,44),(0x45d0fda10028e913700,35,41),(0xd2a3e4969ed4ae3d018,35,44),(0x2c1c36a9490322629fd0,36,38),(0x249919a31c49d0934210,37,43),(0xc13b71eadeab1dda76f8,38,45),(0x131a4f047dd89fd207a0,38,47),(0x312995eba2f3e1f048,40,40),(0x14624c5a30a03e421c0,40,43),(0x4469a1b7928b4809e828,40,46),(0x803c5ce7a3c6808f4530,40,47),(0x19223c034d1938c09e78,40,51),(0xb54dc884a24a8f80ab,41,41),(0xd377973fe47274a2f0,41,43),(0x50a8eaf188b78a625e08,41,45),(0x3f2178b922f51b22aef0,41,50),(0x30f92b6f17d6b6d1f628,41,51),(0x1d6767574cd3688a61c0,43,48),(0xae7c1e64dc634d9fd90,43,51),(0x69d727aeadacd47fef7,44,44),(0x4f594feaa7d32360c242,44,53),(0xe9da39956f395679cb28,47,47),(0x1b9148a2cfb90a2d7f28,48,48)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t105 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N105

namespace W113Vega13.C09.N106
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t106
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t106.length := ⟨by decide +kernel⟩
def p : Fin 15 → CachedRows.Data := ![⟨2,0x5645eb101f4311d7dc72,0x100102111100,[.raw 2 0x37df55f 8 0x12d020204013502]⟩,⟨2,0x66e628131e3e77be6e26,0x110010002111,[.raw 2 0x35f7fd5 10 0x1310201350134012d06]⟩,⟨2,0xbf0178dc8b98e6fb91a6,0x1010010002111,[.raw 2 0x1df7fd5 8 0x13302012d020904]⟩,⟨2,0x444c2f7a46f6cad2c930,0x100120111100,[.raw 2 0x37df55f 27 0xa3105300a2e282d012b0a240a22021b0c1804100a0e1e17013502]⟩,⟨2,0x55ee15ba2281e79a0de,0x11012000111,[.raw 2 0x3d77fd5 8 0x12a02012d020c04]⟩,⟨2,0x5824fff9d72c63113644,0x11010002111,[.raw 2 0x3d77fd5 12 0x133012f012e06012d020c04]⟩,⟨2,0xb13b29d4afad89ccd9aa,0x100101211000,[.raw 2 0x37ddd7f 30 0x12d020a340f2e042b0a257822021b0a1620151a14041308101e0e01af19]⟩,⟨2,0x307d70d888b0c539ca74,0x1001100112100,[.raw 2 0x1f5f5df 10 0x1340201350131012d06]⟩,⟨2,0x38f8ddfd3ff0b7ca13f0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x13502012d020204]⟩,⟨2,0x3decffcd76af57de8d3c,0x1101101012001,[.raw 2 0x175ddfd 8 0x12f020c04013202]⟩,⟨2,0x41aa9c0bcfb1fd0b42c2,0x101101012001,[.raw 2 0x375ddfd 8 0x12f020132020c04]⟩,⟨2,0x9f9e2ed3e3982439e3ca,0x1000110121100,[.raw 2 0x1fd775f 57 0x19331932192d042c012b03f42401c8230a196e180a110a0f320e02ac193232192e182c012b07e8230a2003ae1d141c1e1301fa0e0a0d08fe17]⟩,⟨2,0x44371af7f453add549ee,0x1011021000011,[.raw 2 0x1d7dff5 27 0x135020a3105300a2e282d012b0a240a22021b0c1804100a0e1e17]⟩,⟨2,0x2e64b530813a653f09dc,0x10010102110,[.raw 2 0x3df77d7 8 0x13202012f020c04]⟩,⟨2,0x1a60bf0fd9798958e6fe,0x111001020011,[.raw 2 0x357dff5 57 0x3232192e182c012b07e8230a2003ae1d141c1e1301fa0e0a0d08fe1719331932192d042c012b03f42401c8230a196e180a110a0f320e02ac19]⟩]
def pts : List (ProductTerm t106.length) := [(0x2a443b5162fcf00e745a,13,51),(0x60cead04d6b5453d12bc,14,14),(0x675ea538c0dd0dea8144,14,19),(0x3bde7b6b3516fb6dbe2c,14,20),(0xe3756f29ac86fc21cb14,14,24),(0x471faf84e9894888a468,14,27),(0x22e654589e338f42eafc,14,44),(0x72c985e5848743c232e6,14,53),(0x5d9f8228d3d1ee7b34,15,44),(0x11da707f5af7064d150be,15,45),(0xbd1995e9efc5c60d6164,16,16),(0x17dd929711902b246490,16,17),(0xa4953d9138ed6bf2cb9c,16,26),(0x262605e5c1604d6f2bdc,16,31),(0xa42cd227631550f00ee,16,43),(0x499340b9f862d79bbe0,16,44),(0xdf28f1192c13662f6936,16,49),(0x34635bdd619e043dc334,17,24),(0x1788750029b6963caaba0,17,45),(0x279c97bdc9a5977d6e30,18,24),(0xabdc2b744503cf341bc,19,19),(0x261c70c285d62b1b5588,19,43),(0x2833d1940e094bc25c12,20,45),(0x341513fc0d9f2f335464c,20,46),(0x1f2599913f1a03807412,21,46),(0xc1225fc490f4f20bbdd4,21,48),(0xfa57fa951b8e3c0a564,22,43),(0x144da129194ea3979c9fe,22,48),(0xd8bed6674f1844da6ca0,23,34),(0xef73e164595865bd8e20,23,46),(0xc8c134c57b6283a55600,24,24),(0x33115b50ef51360b5510,24,26),(0x332bd40b3261169e5d6c,24,35),(0x4085c0f5de67f4f3522,24,40),(0x6e2388124dadffc4136,24,44),(0x1115433ca7810283ce00,25,37),(0x1202957515d739a70770a,25,53),(0xf26eb4c1845463ca4950,26,36),(0x9c5238d834795dc5656,26,37),(0x4c2f47aa5e1e30790562,26,48),(0x32b713442a40d91c770,27,29),(0x181585d3c48f8847a668,28,36),(0x6fbe1e927e8d93ead48,28,43),(0x782b4bb10f6fa174ea80,29,29),(0x2e83473e336f27c66f582,29,45),(0x4ef4c80b5a66249ce19b8,30,36),(0x15f27ed55b30a4b660c,30,43),(0x56312741b526d0fecb2,31,43),(0x153d91bedaa198ea585a,32,45),(0x127e9e9c10117f656037a,32,46),(0x208d6aa6b577a088cd90,33,34),(0x48d3a9c618ca42872844,33,46),(0x1d0ff01ac2d62679e0ffe,33,48),(0x49672a020953ecee7642,34,44),(0x4e6b6eb6f32558697846,36,38),(0x2309936a061616a6cdc,36,41),(0x938c64db9fa5352e3652,38,45),(0xc4d4ad131f29930065,38,51),(0x3d5cde6a518672c43277,39,43),(0x1e1b6bdbe8e02d4a529,40,43),(0x2927387d258743632c,40,44),(0xc08d8b90bc154033325,40,46),(0x2ed580ba43c8c552d567,40,47),(0xd8eb4414a90f88c3cc2,40,51),(0x1dcb0c497cdf84d47af0,40,53),(0x1f6ed01b2657ac7185a,41,43),(0x1e48dd0e815d20c9a391,41,46),(0xef5d1c704c256fc8031,41,49),(0x22624061f83a07cd40f,41,50),(0x2d0a4dacda4a3cdbeeac,41,51),(0xb4e1595656eb6b0dcc0,41,53),(0x4d8808b299ac765708,43,43),(0xdbd1467c319b3cfe9d,43,44),(0x2418e7e2fe6c23607161,43,50),(0x32cd6ac8bfae98b455a2,43,51),(0x132d525977d73c77991,44,44),(0xaab4616c4780153a31d,44,49)]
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
theorem conclusion : AffineWireTree.Solves t106 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N106

namespace W113Vega13.C09.N107
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t107.length := ⟨by decide +kernel⟩
def p : Fin 8 → CachedRows.Data := ![⟨2,0x11dd1e876f52f024d0,0x100102111000,[.raw 2 0x37df57f 8 0x12d02012a020c04]⟩,⟨2,0x26dfedeb1ece07860,0x1100102111000,[.raw 2 0x17df57f 8 0x12d020c04012a02]⟩,⟨2,0x9218c194331d64590,0x101101012001,[.raw 2 0x375ddfd 8 0x12f020132020c04]⟩,⟨2,0x253c24fed467a6a70,0x101101210001,[.raw 2 0x375ddfd 10 0x1330200040132020c04]⟩,⟨2,0x38f3ea574007d970,0x210010001111,[.raw 2 0x3df7f55 8 0x131020133020c04]⟩,⟨2,0x6f9a1fc8572a9f290,0x10010201111,[.raw 2 0x3df7f55 10 0x1320200040133020c04]⟩,⟨2,0x2fa2351749256ed70,0x1000110121100,[.raw 2 0x1fd775f 53 0x192d042c012b02de2401962350180a150a10280e01c813192e182c012b089a230a200a1e03b81d0a1c0a16141301f00e0a0d08fe19]⟩,⟨2,0x2fa2351749256ed70,0x111001020011,[.raw 2 0x357dff5 53 0x192e182c012b089a230a200a1e03b81d0a1c0a16141301f00e0a0d08fe19192d042c012b02de2401962350180a150a10280e01c813]⟩]
def pts : List (ProductTerm t107.length) := [(0xfed870713018bb60,12,25),(0x43738084ae07ff520,12,33),(0x52c3bc697c1d60d8,13,44),(0x2153a3ac6574709600,14,14),(0x1a7fec58eadbd8a2c0,14,24),(0xcd0141de20789f7e0,14,29),(0x47c013c16d71ae4fa0,14,36),(0x30dff05fff75cf0f0,14,42),(0x19717f3c0fbc81648,14,44),(0xa471531f7615e79a0,14,47),(0x17d4099a6d736ff7a0,15,36),(0x14617282fc793fc06,15,44),(0x35348159eebdedc60,16,16),(0x110026b3ec9d9d3da0,16,34),(0x39e0fc687a9a3108,16,44),(0xaa49579153f29f5b0,16,50),(0x20a69051b0ee853200,17,36),(0x14c4bb99af52c7882,17,44),(0x1c2af66a12ea984820,17,51),(0xc7e9019022f685f00,18,34),(0x4626d87fb7da9db0,18,40),(0x64d30406d42c3820,18,43),(0x14e7bdad6cedf5c8c,18,44),(0x9ce8930d61ba2ade0,18,51),(0x36affb083b0f5260,19,43),(0x7522ba974e8b27420,20,46),(0xe0aede307e1401910,20,50),(0xd3a8a3d4e0488520,21,24),(0x65a5eec405c4d0880,21,37),(0x82e8aefe3b38ffa0,21,43),(0x9e155a4df4b465a40,21,48),(0x270330b0a2edecec30,21,51),(0x495ac84c7b1cadc50,22,37),(0x10ee8b75bf1f1bbf0,22,43),(0xeec4c6a1bca2cf0,22,44),(0x133ccfec89c5d1cb70,23,51),(0x785e6399b4af14fe0,24,24),(0xce6de39a2805f9ff0,24,42),(0xb3e007ded23432d30,24,45),(0xb46bad5b4d0b7e00,25,43),(0x6eef1eb2451356b80,25,48),(0x122ea6cf26c97d450,25,51),(0x2a271b87c80405c100,26,36),(0xb946d5367a3891a0,26,44),(0x58b8e0ff00b6f94e0,26,51),(0x2f02f45f7e35f260,28,43),(0x462a70c36fe6a65e0,29,29),(0x27fa7ced2924f9e0,29,36),(0x15e6f5be5b024a5840,29,42),(0x629d19c40846bff0,29,43),(0xad700cc35df4fdd0,29,44),(0x48ddc1fb0268b5380,29,50),(0x9015c0704e00b3e0,30,43),(0x7a6875831ae437c0,31,43),(0x7940b3d6aa870f5c0,31,48),(0xc90df24d9033ec920,31,51),(0x130584f531eb5f4920,33,36),(0xddde3d648a26ad700,33,48),(0x3c859c58a1b5e4a8a,34,44),(0x174e8d4517d8247160,34,45),(0x47d5ec2d0645c44f0,36,38),(0x4d8eefa4fd95a02e0,36,41),(0xb3bd772febe2e69,40,44),(0x9e4e06ddc9991ac0,40,45),(0x755e0d472b611608,40,47),(0x15421af23aaf37200,40,49),(0x22ecb1457f29d68,41,44),(0x20f64be7fc52d88d0,42,43),(0xe950580bb3be8a38,43,49),(0x656644fbfe2ea580,43,50),(0x23b2b7e852975a85b,44,46),(0x357e274b77af9a42a8,45,47),(0x45380c191917fbbf08,45,48),(0x359f804e988e7e9f8,46,46),(0x89ec142519c22e460,47,47),(0xadac6b27e8355ae50,48,50)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 1
def width : ℕ := 90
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
theorem conclusion : AffineWireTree.Solves t107 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N107

namespace W113Vega13.C09.N108
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t108.length := ⟨by decide +kernel⟩
def p : Fin 15 → CachedRows.Data := ![⟨2,0xa4522837b7ca512c8434,0x100102111000,[.raw 2 0x37df57f 27 0x12d026431042c012b4b2a0196240a1f1e160a150a14500e01c815]⟩,⟨2,0x3e6f88bf29bd695469ba,0x1100102111000,[.raw 2 0x17df57f 8 0x12d020c04012a02]⟩,⟨2,0x84e88dea8c2b61f5bf00,0x100101211000,[.raw 2 0x37ddd7f 31 0x12d020f2e062b0a2501c822021b0a1630152e140413041108102e0e01ff19]⟩,⟨2,0x493f989ac03e520e2fc4,0x1001201110000,[.raw 2 0x1f7d5ff 25 0x131022d300a2f012b1e241e22081f021b08160412060e3c15]⟩,⟨2,0x48d4b3970f833f449136,0x1001101210001,[.raw 2 0x1f5ddfd 10 0x1310200040130022304]⟩,⟨2,0x74d6a6e79af3d429c88,0x1101001211001,[.raw 2 0x177dd7d 28 0x72c02de230420021e041a0216019412480e040d02ed13012e022404]⟩,⟨2,0xc5ca95049da1c0b4198,0x101201011001,[.raw 2 0x377dd7d 10 0x12f02012e0224020c06]⟩,⟨2,0x49b9128a1c8dfcbe078,0x110010201111,[.raw 2 0x35f7f55 21 0x1430012b50232822101f021e0a16320b4111013102]⟩,⟨2,0x105b0817b150d1a5860c,0x110101020011,[.raw 2 0x35ddff5 39 0x192d042c012b02de24019623501d0a150a10280e01c813062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x3ef0c774e2a4eb8e5178,0x1000110121100,[.raw 2 0x1fd775f 53 0x192d042c012b02de2401962350180a150a10280e01c813192e182c012b089a230a200a1e03b81d0a1c0a16141301f00e0a0d08fe19]⟩,⟨2,0x2144a95f3c2365d39252,0x1011010200111,[.raw 2 0x1d77fd5 31 0xf2e062b0a2501c822021b0a1630152e140413041108102e0e01ff19012d02]⟩,⟨2,0x3f7ce5d2e35abcb1f322,0x1011012000111,[.raw 2 0x1d77fd5 27 0x6431042c012b4b2a0196240a1f1e160a150a14500e01c815012d02]⟩,⟨2,0x3a9fe2221d993a4efa14,0x110210001110,[.raw 2 0x35f7f57 8 0x130020131020004]⟩,⟨2,0x5acf231f273992fb374,0x111001020011,[.raw 2 0x357dff5 53 0x192e182c012b089a230a200a1e03b81d0a1c0a16141301f00e0a0d08fe19192d042c012b02de2401962350180a150a10280e01c813]⟩,⟨2,0x38d22b0394f3379adc8,0x1001010121100,[.raw 2 0x1f7775f 39 0x62c012602ac230a1a78183c0e02c50d192d042c012b02de24019623501d0a150a10280e01c813]⟩]
def pts : List (ProductTerm t108.length) := [(0x96cd402e63fb89771c4c,11,44),(0x4b751d0d134c1e8de844,13,14),(0x58bc57ccdbcdd931954,13,44),(0x10b706ca5517792cd2e4c,14,14),(0x29e3f87bd0ea331bf13c,14,20),(0x10cb60193fe17d7de975c,14,24),(0x1f7b3ecf43d6dd7824e0,14,29),(0x5f61e404a8023d08ae8,14,31),(0x4f899f42ab82b50af6c4,14,33),(0x7c7669ad7d236453a43a,14,49),(0x49e569208b96b6fbfcc,15,43),(0x7204c9a70a746363ce4,15,44),(0x4e30ab5603f6db99bc58,16,16),(0x2d6bf3a179f921e13760,16,17),(0x713056717fd3349ae278,16,19),(0xcd6b54717c55119044d0,16,22),(0xf953a71b09de3378fc00,16,34),(0xd2c8675567df687cc92,16,43),(0x5aeef5a406b90f274d6,16,44),(0x822641c5645a747a822,17,44),(0xa773fae3ba347b1af540,17,45),(0x3474ae34f254c652b3b0,18,18),(0x10b9c09219e78ce8e9f3c,18,34),(0x335f275e3306dd1c708,18,44),(0x8db4240673052b8c3dbc,18,45),(0x3101b9d37689a60c1708,19,29),(0x4c9ed6309c3c8d565c40,20,35),(0x1458d55fe56f207f59d8,20,43),(0x11460a7832e2a5fe24f0c,20,46),(0x25914a5a0e8258294624,21,43),(0x96b8aea790be22e36202,21,46),(0x1d3a3bf5d34e8020bdb6e,21,48),(0x216b197371c8c5ea13ef8,21,49),(0x2276c7b4aa0d2d6e6f7f8,22,34),(0x5819231611b693bac0f6,22,37),(0x38ca03e3f74f1c54766,22,40),(0x9b09ac9e614731c60b0,22,43),(0x29274c7f4f205865d23e,23,46),(0x38a2564125af3e88c02c,24,24),(0x3101b9d37689a60c1708,24,26),(0x12244401b8ecaac6c3b8,25,27),(0x54a811462fb59035268,26,43),(0xcef5234f559efd2d7ca,26,44),(0xe444dda3352b90d66d48,26,48),(0x1d51d5dc7e4cfcd9f2d92,26,49),(0xcf91df90808f65e64b4,27,31),(0x18bf19ed92ffecb1f18,27,43),(0xef00ffbb137de8edfd94,27,45),(0xed9e2e17714058924ce0,28,45),(0x6840c945d5c9091a5382,28,49),(0x4767b8c8e3382f259a4c,29,29),(0x54f7110ed4e4b9119ca,29,44),(0x8a2541f18068f59dac8,30,43),(0x3b845e03e00e01c2e4d62,30,48),(0xfbc4552c7a9b130c0326,30,49),(0x168ce52f4fa86dab10e0,31,43),(0x6b7707e7adb96b9adaa4,31,46),(0x2c2f3fdf9a8fb1624f66,32,46),(0x11f4308da11786887f5e0,32,49),(0xc0ddc3a3bf39734c334,33,43),(0xd35949bab8d23d4d3128,33,48),(0xe9a4c292f5c4a7ce360,33,49),(0x48d213113bcdaaa522a4,34,44),(0x7300e311f01824938614,36,38),(0x42b5eed5a7453e0d1af,38,46),(0xe0d4657a384b5482fb0,38,48),(0xf4eef31082fd26ca81,40,44),(0x1007441300e922c97b04,40,46),(0x12899f4bccb59df22c58,40,47),(0xa5e9837939598ae0ca,41,43),(0x114c1de131b067cbbc4,43,43),(0x4324c26090610822f7,44,44),(0xda33772568f1f0ab45,44,46)]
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
theorem conclusion : AffineWireTree.Solves t108 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N108

namespace W113Vega13.C09.N112
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t112.length := ⟨by decide +kernel⟩
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1d7316f244599107d578,0x100102111000,[.raw 2 0x37df57f 25 0x12d0205331930012c142a32240221021802150a14160e3715]⟩,⟨2,0xc2e9a9b237c657f78d8,0x1100102111000,[.raw 2 0x17df57f 8 0x12d020c04012a02]⟩,⟨2,0x161be3102c136069778c,0x111021000011,[.raw 2 0x357dff5 28 0x133020b041930042c012b02de240196230a1e50180a10280e01c813]⟩,⟨2,0xfbfb29ef76cedbc7e5c,0x11012000011,[.raw 2 0x3d77ff5 26 0x13302192d042c012b02de240196230a1550110a10280e01c813]⟩,⟨2,0x2612d8044d01f1e65578,0x1101210001,[.raw 2 0x3f5ddfd 34 0x130012f012e022408072c02de230420021e041a02160212019210480e040d02ed15]⟩,⟨2,0x187d146fea74e8051354,0x100101211000,[.raw 2 0x37ddd7f 31 0x12d020f2e062b0a2501c822021b0a1630152e140413041108102e0e01ff19]⟩,⟨2,0x24bc25ba5f13029b8680,0x1100120111100,[.raw 2 0x17df55f 23 0x502d032b021f021a201802131e10040f200e5513013302]⟩,⟨2,0x1417567f77529fc1c928,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1930042c012b02de240196230a1e50180a10280e01c8130133020b04]⟩,⟨2,0xc6967d97c0311c0acb4,0x1101001210001,[.raw 2 0x177ddfd 8 0x130020b04012702]⟩,⟨2,0x19280123c03f6da96dc,0x11012000111,[.raw 2 0x3d77fd5 8 0x12a02012d020c04]⟩,⟨2,0xd3eee19a6b904ffa458,0x1001010121100,[.raw 2 0x1f7775f 48 0x62c012602ac230a1a78183c0e02c50d19331930192d082c022b06a02402de230a210a2001b41d0a191e105a0e03db1b]⟩,⟨2,0x2336f1b1456ca0da1c,0x1011010200111,[.raw 2 0x1d77fd5 31 0xf2e062b0a2501c822021b0a1630152e140413041108102e0e01ff19012d02]⟩,⟨2,0x6149ca6d5e3ed114b6c,0x1011012000011,[.raw 2 0x1d77ff5 10 0x133020c04012d020204]⟩,⟨2,0x11eda79ddb8c504aaff4,0x110101020011,[.raw 2 0x35ddff5 48 0x19331930192d082c022b06a02402de230a210a2001b41d0a191e105a0e03db1b062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x16c5730d9f8786ad22f8,0x11010200111,[.raw 2 0x3d77fd5 25 0xf302d2e012b2822081f081b0816021502124113012d020c04]⟩,⟨2,0xbe0def9b23d7e4d1f74,0x111001020011,[.raw 2 0x357dff5 53 0x192e182c012b089a230a200a1e03b81d0a1c0a16141301f00e0a0d08fe191930042c012b02de240196230a1e50180a10280e01c813]⟩,⟨2,0xc146c3482db69923578,0x101201011001,[.raw 2 0x377dd7d 10 0x12f02012e0224020c06]⟩,⟨2,0x57544a4f68b471c0728,0x1101201011001,[.raw 2 0x177dd7d 10 0x12f020c04012e022404]⟩,⟨2,0xee6fe7a044c0951f640,0x110110201110,[.raw 2 0x35d7f57 29 0x1c82f01e12e192d012c092b5a1e0a1c141b0a1a01c81003f415013002]⟩,⟨2,0xb899b510ce82a695bcc,0x110121000011,[.raw 2 0x35ddff5 23 0x1330224020b06062c012602ac230a1a78183c0e02c50d]⟩]
def pts : List (ProductTerm t112.length) := [(0x470966454d303f5cfba8,1,29),(0xd65adaed5978bea2d70,12,43),(0x48a186efa6faa608f7c,13,44),(0x363f5f672d8e0ab0d338,14,14),(0x18c5da46a3413e488da8,14,16),(0x263ee3f4fee5ae23b60,14,18),(0x2544fe8a9ccc5a6938c0,14,29),(0x2872e594e8e8ad83fd8,14,44),(0x765be67de22319c8972c,14,47),(0x3fbba53e5c97521b650,15,44),(0x7406e136600f62dff0ac,16,16),(0x8192a5ce99e2cb3fe78,16,17),(0x594797b69d2f07a517d0,16,29),(0x27062f736e806d1e4ac,16,43),(0x9d1dbf328fe23376cd0,16,44),(0x17c46033c99fcd0ff090,16,46),(0x534cb2b4caf20333a64,17,17),(0x6a58a9abae63e4f1540,17,19),(0x6f3fad64632372319c,17,44),(0x5cdda3b6806447bf6e48,17,45),(0x119a3e47ea1d7d96fcd8,18,24),(0x48caeb815b4703677c0,18,44),(0x1f2ef617dbd8a57d414,19,43),(0x63fe8578fd523cf54,19,44),(0xbeba7b294b8dea0a5f0,20,25),(0x8a81c58249c1620b4638,20,36),(0x471bd7352b109b761010,20,46),(0x73cf17b7cd866b576134,20,48),(0x72aca7a17a1c68f630d0,21,36),(0x20ff93bb7140f46e777c,21,48),(0x296582269a5a166eb1c,22,43),(0x1c44ec0a4231ab94324,22,44),(0x181b200bc6fe38c43a4,23,43),(0x16b036d3aeba0f1531c0,24,24),(0x13c214031fa9e27e2230,24,26),(0xb774cb951786826f380,24,49),(0x10c8a8da1ee9d763cce8,25,29),(0x406ec8c6216936df3988,26,34),(0x10b98db630f949d3c58,26,44),(0x98210a9ead6ceb1514,28,44),(0x366bc9a492b654066d98,29,33),(0x6b06c487469284dd2460,29,35),(0x6531e9a612b42bd00200,29,36),(0x5d139ef8d140931d1c,29,44),(0x7321dd17c5df08c8e218,29,45),(0xf0dba62e1150e6e5f30,29,50),(0x4c5482f99d069d4ae328,30,34),(0x75b9531e524c455014d0,31,34),(0x10483a77790d696b51940,32,36),(0x665f2a911159687fa40,32,45),(0x512d99f2287f9eff34c,32,46),(0x71e4329031437d8e0c,34,38),(0x7052d770690a8ebbd98,34,40),(0x1229a337de881d6f5ce4,34,44),(0x2473044348c150be4770,36,38),(0x82cb97b01bb3764958,38,48),(0x1a962a6aeb98f93c550,38,50),(0x313668566fc3b07ddea8,39,46),(0x4408e9abaed0236d50,40,43),(0x173702d5b1c6af064de,40,46),(0x260dbefbce4f8aaea8,41,43),(0x813f48e5397048b70f8,41,48),(0x45d5dfd9aeca9b1707,43,43),(0x34deb251a0b93fcf6a6,43,49),(0x8ac3e6985be2bf50138,43,50),(0x1f1d5e9c0926ffb4850,44,46),(0x15f8ee4171ebda343ad68,45,47),(0xf31e10bd9143b229394,46,50),(0x51afb53c4593f3cce61e,47,47),(0x4964f6c2420db1ffcb80,48,48),(0xf053e919e72c25cc2d53,51,51)]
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
theorem conclusion : AffineWireTree.Solves t112 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N112

namespace W113Vega13.C09.N113
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t113.length := ⟨by decide +kernel⟩
def p : Fin 18 → CachedRows.Data := ![⟨2,0x5684e025206989c13435e,0x1100100111200,[.raw 2 0x17df57f 6 0x13302012a02]⟩,⟨2,0x6d33e3d89aced3201fd0,0x1100102111000,[.raw 2 0x17df57f 8 0x12d020c04012a02]⟩,⟨2,0x48511226f9d9a541fb18,0x100101211000,[.raw 2 0x37ddd7f 30 0x12d020a330f2e042b0a257822021b0a1620151e14041304101e0e01af19]⟩,⟨2,0x354f0ae7e5fa344f35a68,0x100102111000,[.raw 2 0x37df57f 27 0x12d022d30022c2d2a5f240121011d0118011703151314280e6417]⟩,⟨2,0x97b79898b1449af606ce,0x1101210001,[.raw 2 0x3f5ddfd 34 0x130012f012e022408072c02de230420021e041a02160212019210480e040d02ed15]⟩,⟨2,0x1e70b8353946172a92be8,0x1101001210001,[.raw 2 0x177ddfd 8 0x130020b04012702]⟩,⟨2,0xd498d92d5f493dc6d388,0x1001001210001,[.raw 2 0x1f7ddfd 29 0x1300201c82f01e12e192d012c092b5a1e0a1c141b0a1a01c81003f415]⟩,⟨2,0xe30ee74aed977b0e0b8,0x1000110121100,[.raw 2 0x1fd775f 53 0x192d042c012b02de2401962350180a150a10280e01c813192e182c012b089a230a200a1e03b81d0a1c0a16141301f00e0a0d08fe19]⟩,⟨2,0x66ccba167b310739a4d8,0x1001010121100,[.raw 2 0x1f7775f 39 0x62c012602ac230a1a78183c0e02c50d192d042c012b02de24019623501d0a150a10280e01c813]⟩,⟨2,0x1f4ccca982a4d6626b232,0x110110201110,[.raw 2 0x35d7f57 29 0x1c82f01e12e192d012c092b5a1e0a1c141b0a1a01c81003f415013002]⟩,⟨2,0x13651c519d80ee30b2976,0x1110010201110,[.raw 2 0x15f7f57 34 0x72c02de230420021e041a02160212019210480e040d02ed150130012f012e022408]⟩,⟨2,0x7b44940ef2717e03f4a4,0x1102101011001,[.raw 2 0x17ddd7d 8 0x12f020c04012e02]⟩,⟨2,0x290b6eada52b8b18e9ba,0x1101201011001,[.raw 2 0x177dd7d 10 0x12f020c04012e022404]⟩,⟨2,0x96c7b2707c87048cf6ac,0x102101011001,[.raw 2 0x37ddd7d 8 0x12f02012e020c04]⟩,⟨2,0x8151acc43d18bfc948ee,0x101201011001,[.raw 2 0x377dd7d 10 0x12f02012e0224020c06]⟩,⟨2,0x19829d7913a5c867a9e2a,0x111001020011,[.raw 2 0x357dff5 53 0x192e182c012b089a230a200a1e03b81d0a1c0a16141301f00e0a0d08fe19192d042c012b02de2401962350180a150a10280e01c813]⟩,⟨2,0x17e0ad6f33cb894321fb2,0x11011000211,[.raw 2 0x3d75ff5 6 0x12a02013302]⟩,⟨2,0x9e558851ee73997f03ae,0x11011020011,[.raw 2 0x3d75ff5 11 0x12c192a01291907013302]⟩]
def pts : List (ProductTerm t113.length) := [(0x1caca99de19e3404e84c2,11,44),(0xca53964408b5e3d82152,12,43),(0x18fcd91b412cf85f26a0,13,16),(0x137a76720e8f79a5b8be,13,44),(0x6fbf83a58099da0188844,14,14),(0x139a8e6678e3d3dc61d28,14,16),(0x175d730cc7c7b20451880,14,20),(0x439db110e631075d58b8c,14,29),(0x50d6f2b463e1c057e390,14,43),(0xa3a582b520debc351712,14,44),(0xc9761fda6c46ee4f7410,15,16),(0x5b12845714eea2d2652e,15,44),(0x6f3d178a54f499e31fd28,16,16),(0x35d4665aab94d74360650,16,27),(0x4e3d40dd899527aa3db40,16,29),(0x735c35714ebbec4f1542,16,43),(0x14c5619578dfffd33b2ca,16,44),(0x143c4282367a5982fd3f8,16,46),(0x4571e278694b545c00362,17,45),(0x317aba999a841ff7b1266,17,51),(0x23b8dc888299483dfa72,18,43),(0x949358a045bdc0650d6c,18,44),(0x23ab62d56994c3ee59454,19,29),(0x2e7f50deed5181d21d68,19,43),(0xa1b756e7ff80801f4ad0,20,25),(0x90d07890c7d3b01c68754,20,46),(0xb13214ceef4b457709790,20,48),(0x1b857768543cb8f90c94,22,24),(0xcb227d237b273e6bd700c,22,36),(0x4dd0db02fe9faa723ade2,22,37),(0x16ccc152dcea57240386a,23,46),(0x8e7bd9dfcc06fc4e33f90,23,48),(0xb499874f4bbe2b953af8,24,24),(0x23ab62d56994c3ee59454,24,26),(0xf9e3f1ab373e50a6d240,24,45),(0x1d55ebfa0c1f3780b9fdc,26,36),(0x3545e8b8e7555cfef136,26,44),(0xc3ffb4f34a267caa4b33a,27,47),(0x6c475abebe6eb8d7532e8,28,36),(0xe05b90247431a3eed56,28,44),(0x12aff4b92e3c3a04f7828,29,29),(0x4a8fdc4eb1c6bb2663da8,29,30),(0x2a1b28a626cff56fa9ac8,29,35),(0x32db5f5527c90d9891c4,29,43),(0xa63cfaaad54a335f6b04,29,44),(0x10f4f6786b151eb59c6b2,30,51),(0xa5988f91882b290328d90,31,34),(0x34076bc4de9db15580d6,31,37),(0x2cc2d0061900754ace6,31,40),(0x1d41b6549786157f9a490,31,46),(0x207c24f52571130782458,31,47),(0x6c99aacdf1788d5a0af2,34,38),(0x1a59fef9c2f9f9fc9b7ba,34,44),(0x2e4b475165967c384f976,36,38),(0xd7452b3129752b4aa356,36,41),(0x3e8fe9a4d86ff93ce6f2,38,45),(0x331510cc145fddd2420b,38,47),(0x68aa5d5d93ce0240e27d,40,42),(0x7ad5b57f2656f40dd88,40,44),(0x264c23811adb319ba850,40,46),(0x71650f1ef2f8b3e2ba19,40,47),(0x3f77357ba4482e46e641,41,46),(0x4cd12c4f5f819e6ec88,43,43),(0x4ebc9f88ac47442538f5,43,45),(0xae0af1dba5aad27924cc,43,48),(0x197c8aaeb71d69aa8aea,43,50),(0x2e3d902a95b9aea8f13c,43,51),(0xc0f88acbc7a84861c42,44,44),(0xdf7461625b6287106aa,44,46),(0x737408445302c583e8a21,47,47),(0x56a198d272e130a394c92,48,48)]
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
theorem conclusion : AffineWireTree.Solves t113 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N113

namespace W113Vega13.C09.N114
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t114.length := ⟨by decide +kernel⟩
def p : Fin 17 → CachedRows.Data := ![⟨2,0x4479f7aa7bb9a212a46722,0x100102111000,[.raw 2 0x37df57f 27 0x12d022d30022c2d2a5f240121011d0118011703151314280e6417]⟩,⟨2,0x5fcacfbaddaf120e39d5ac,0x1001020111000,[.raw 2 0x1f7f57f 31 0x132020304052b01fa240221041f321e361b021902150213040f320e028917]⟩,⟨2,0x499087d10bf8b1bd0def3e,0x1001001210001,[.raw 2 0x1f7ddfd 29 0x1300201c82f01e12e192d012c092b5a1e0a1c141b0a1a01c81003f415]⟩,⟨2,0x27c47a50460fe0e42a2c32,0x1120111000,[.raw 2 0x3f5f57f 28 0x132012f0127061930042c012b02de240196230a1e0a10780e01c811]⟩,⟨2,0x696bb89f5f8bdd96c60e44,0x101201011001,[.raw 2 0x377dd7d 10 0x12f02012e0224020c06]⟩,⟨2,0x3fee589c3ab7d14eab9c82,0x100101211000,[.raw 2 0x37ddd7f 31 0x12d020f2e062b0a2501c822021b0a1630152e140413041108102e0e01ff19]⟩,⟨2,0x5a414211f627097b803ae,0x1101210001,[.raw 2 0x3f5ddfd 34 0x130012f012e022408072c02de230420021e041a02160212019210480e040d02ed15]⟩,⟨2,0x140cd550d2c507baae53c6,0x1000120111000,[.raw 2 0x1fdf57f 33 0x132022402030601c82f01e12e192d012c092b5a1e0a1c141b0a1a01c80e03f415]⟩,⟨2,0x13a984bfd731616b60cc1a,0x1001010121100,[.raw 2 0x1f7775f 39 0x62c012602ac230a1a78183c0e02c50d1930042c012b02de240196230a1e501d0a10280e01c813]⟩,⟨2,0x17acbcddbc08f311184fca,0x110101020011,[.raw 2 0x35ddff5 39 0x1930042c012b02de240196230a1e501d0a10280e01c813062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x6ebeb327a546bfdb916f6,0x1110021000111,[.raw 2 0x15fdfd5 28 0x1930042c012b02de240196230a1e0a10780e01c8110132012f012706]⟩,⟨2,0x117477bc0dd2503eaf7e22,0x1011010200111,[.raw 2 0x1d77fd5 31 0xf2e062b0a2501c822021b0a1630152e140413041108102e0e01ff19012d02]⟩,⟨2,0x3756b8bc0e511fc1f58a0,0x1011012000111,[.raw 2 0x1d77fd5 27 0x2d30022c2d2a5f240121011d0118011703151314280e6417012d02]⟩,⟨2,0x2685a55de264e1c80dc49c,0x11010200111,[.raw 2 0x3d77fd5 25 0xf302d2e012b2822081f081b0816021502124113012d020c04]⟩,⟨2,0x1d6c54f65eb226f08222d6,0x111001020011,[.raw 2 0x357dff5 53 0x192e182c012b089a230a200a1e03b81d0a1c0a16141301f00e0a0d08fe191930042c012b02de240196230a1e50180a10280e01c813]⟩,⟨2,0x1679e02b6da6a7bc7973e,0x1000110121100,[.raw 2 0x1fd775f 53 0x1930042c012b02de240196230a1e50180a10280e01c813192e182c012b089a230a200a1e03b81d0a1c0a16141301f00e0a0d08fe19]⟩,⟨2,0x15969c4d8689a2807f2b8c,0x110110021110,[.raw 2 0x35d7f57 34 0x3f432192e182c012b01dc210a1e01e61b14180a1301e6100a0f140d04d819013002]⟩]
def pts : List (ProductTerm t114.length) := [(0x760cc420cf2c36aee2b9c0,11,18),(0x39b29c1df213e19e183e50,11,44),(0xd70a600c5bb49d1b6c25c,13,29),(0x38c7db96c2cd161b8906,13,44),(0x5b77b5ea89602c9fb64a6c,14,14),(0x10d6fd5bbda53062ebb258,14,18),(0x2851bde137305bdada3368,14,22),(0x9a2d1f910e932f3da7a04,14,43),(0x27592d8b8053385ab2be8,15,17),(0xb27ceae43b78fa49e8aca,15,44),(0x850cf766e90dd22827f6,15,49),(0x9e6937e456b644a98be5d8,16,16),(0x233405397b284f79d87654,16,17),(0x3a8d60921a9d876b056800,16,22),(0x275cb379ea5a2720e528,16,32),(0xf39550bd6a8e611560584,16,44),(0x25edbedc360d31a702171c,17,17),(0x2bc65f57778eb18e551ed4,17,24),(0x3d9478b2ea0b0f0a592b4c,17,25),(0x16346301a50bc55aa5ded8,17,36),(0x2101f30789e12e399ecec,17,38),(0x180651262b7b30fee442e,17,41),(0x4796682e2d090cb0c3e8fa,17,45),(0x78275df37ea2417f58ed78,17,50),(0xd6195dc5ba89928c442ac,18,43),(0x40424564926ff7ff3111e2,18,45),(0x2ad07e87c92460996c85ac,18,47),(0x267dadf57bd91ea0aabe2c,19,29),(0x7988c30f22f667da4fa1c,19,44),(0xe9d4f19a6fb856a245af8,20,43),(0xa00e0631240fea85499dda,20,46),(0x6906df57885e377f903898,20,49),(0x5f9801e92466cdacbba124,21,29),(0x2735336b036d68ccb6240c,21,46),(0x22a536b61f2c7055eb12,21,49),(0x7cdd0e02081a7cdd8c6950,21,50),(0x1ef4f1981add9a5196f768,22,29),(0x7c497d2625cb22778f67d8,22,36),(0x1319e0dc9ad0e1276e76f8,22,43),(0x60f1fb03dd87dd001d0abc,22,50),(0xc116d0217516bc1a87f718,23,50),(0x1c96cc664db614586a4f4a,24,48),(0x6c8e4b0f3c1e18de0f04a,24,50),(0x46389b3d2536cedddf56c4,26,50),(0x617c59a4636ba28173df1a,27,50),(0x2928e67b6d50edb3f362,28,44),(0x19d731c041d02c2363bee4,28,45),(0x19528fe6b870f647b80238,29,29),(0x57a072a9a1a658f843d20,29,33),(0x449b3fa99b1dd8367d5ec,29,41),(0x4d030c1e587b73d3df6c,29,43),(0x46ac39d1c1e788f25d91c,29,44),(0x4da59754a5470ed5c7ce50,30,34),(0x97e187c2c95de2af953bc,32,32),(0x3c966087970d3cd4ed1c94,32,36),(0x1d7dbe46ba2f855fdd6d64,32,46),(0xceb67dda9561d406d778,32,49),(0x14a62c4673eff74f0c468a,33,49),(0x1732e2f6e0189727f17ed2,34,41),(0x3776a324520c5eb38659ee,36,38),(0x3b8087157b056754177b6,38,46),(0x23d8c2ceaff392d533b64,38,49),(0x330c187893d36a51481f0,40,47),(0x85265118cc0e1a8e50b,41,44),(0x3413834bd5de54ffa7318,41,46),(0x1b0c05d126d8a5c0d4ba1,43,44),(0x8167df5b003fe85f5cb65,43,45),(0xdbf6466bd495473c57f72,43,47),(0x10b257f53407072f648576,43,48),(0x49d124bf624b0b8119053,43,49),(0xb99acf1d083832bcd190,44,44),(0x1c6206e3f87c9651e6a175,44,46),(0x7fa7ac7fd42ab7c948737,44,50),(0x20ccb8e8bfe5f8f2688fe7,46,46),(0x88a02a2a4bb928865ab807,47,47)]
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
theorem conclusion : AffineWireTree.Solves t114 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N114

namespace W113Vega13.C09.N116
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t116.length := ⟨by decide +kernel⟩
def p : Fin 20 → CachedRows.Data := ![⟨2,0x56766a5fa33a94af0f8ac38,0x1102101010001,[.raw 2 0x17dddfd 8 0x13202012e020304]⟩,⟨2,0x1d64e2727bf57a90d12de90,0x1100102111000,[.raw 2 0x17df57f 8 0x12d020c04012a02]⟩,⟨2,0x39ab224a04a9bbfcb30e0e0,0x1001001210001,[.raw 2 0x1f7ddfd 29 0x1300201c82f01e12e192d012c092b5a1e0a1c141b0a1a01c81003f415]⟩,⟨2,0x209418e12879adb8a45b328,0x100102111000,[.raw 2 0x37df57f 21 0x12d0205320f30012c142a282404150814100e2d11]⟩,⟨2,0x79e40d3d88a01cfc0ca20c,0x1101210001,[.raw 2 0x3f5ddfd 34 0x130012f012e022408072c02de230420021e041a02160212019210480e040d02ed15]⟩,⟨2,0x15294433815377d1f7be318,0x1101101020001,[.raw 2 0x175dffd 35 0x1320205a32e292c0e2b322478210a2001821e018219018215018c10780f0a0e07e819]⟩,⟨2,0x1e94effd750aa7b3268f344,0x101201011001,[.raw 2 0x377dd7d 10 0x12f02012e0224020c06]⟩,⟨2,0x11f266f347494a6c221b2fc,0x110101020011,[.raw 2 0x35ddff5 38 0x5310530012c5a2428230221161d02190410080e3715062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x90520f209d913a78625950,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020130020b04]⟩,⟨2,0x2321c39ce79e1b257e8a130,0x100101121000,[.raw 2 0x37dd77f 34 0x12d0201962e102c132b01962401821d01821864151e14641001be0e02ac0c03db17]⟩,⟨2,0x13efbef14c372d135659768,0x111001020011,[.raw 2 0x357dff5 56 0x192e182c012b089a230a200a1e03b81d0a1c0a16141301f00e0a0d08fe1932311930042c012b01c82414193c180a150a112810320201c817]⟩,⟨2,0x5cdf9215744b50cf7f9a7c,0x1000110121100,[.raw 2 0x1fd775f 56 0x32311930042c012b01c82414193c180a150a112810320201c817192e182c012b089a230a200a1e03b81d0a1c0a16141301f00e0a0d08fe19]⟩,⟨2,0x32355a568143b494f4ba0c,0x12010101110,[.raw 2 0x3df7757 8 0x12e020304013202]⟩,⟨2,0xc2b6fe82b8ee35d438c258,0x110110201110,[.raw 2 0x35d7f57 29 0x1c82f01e12e192d012c092b5a1e0a1c141b0a1a01c81003f415013002]⟩,⟨2,0x6988b46499365bbaa63470,0x21100111010,[.raw 2 0x3f5f577 27 0xa300a2e0f2d012c0a240a220c1d04160a1402101e150131020c04]⟩,⟨2,0x1124d27c80d29869b86a378,0x1001010121100,[.raw 2 0x1f7775f 38 0x62c012602ac230a1a78183c0e02c50d05310530012c5a2428230221161d02190410080e3715]⟩,⟨2,0x116086d3ad3ad2e32d3038,0x11012000111,[.raw 2 0x3d77fd5 8 0x12a02012d020c04]⟩,⟨2,0xe0ec5f7730f02e8b9119e4,0x120011000101,[.raw 2 0x37f5fdd 28 0x13102039030112c02290a2101a01d0a1601aa140a1101a01003a913]⟩,⟨2,0xdc3a52459e9c10a4407d94,0x1010010021111,[.raw 2 0x1df7f55 37 0x482c352b07b62464213218321702a21501f01402d41003e00e320d0aad170132012e012d06]⟩,⟨2,0x1434d291d9dedbaf6eebca8,0x10010121100,[.raw 2 0x3df775f 39 0x3a93102933003db2e262c062b042802c5273c20141928183c153c1001820f07b61b0132020104]⟩]
def pts : List (ProductTerm t116.length) := [(0x23442aab41c6b703db68ac0,13,20),(0x64545caac00a73c857866a0,14,14),(0x32120ec5706d2bbf5816614,14,20),(0xfc7743609a0b8053f3668c,14,43),(0x143acdba48639c6a087814,14,44),(0x784717e97b68c48584dd86,15,44),(0x6c030b9ea489e2ad556ad10,16,16),(0x75338f564c9954c10b14b0,16,20),(0x524423b52c5441787d19380,16,22),(0x1c7253341402dcef4d2be8,16,32),(0x13336f610582fd3a5bb04dc,16,43),(0x3a14f0b1093c1ed545b6778,17,24),(0x45e9ec6e7054a0c1885750,17,43),(0x563a7f8e66f9e206dc54a28,17,45),(0x2c9893ba9bd48c595b241e8,18,50),(0x140c4ebc674646652b399a4,19,19),(0x1ff86eb4dc01147f638330,19,25),(0x1220bc71e2f540a0838276,19,43),(0x331d9bf01cdfb2fe2f920c2,19,45),(0xb51c2cc5732941296ed4a9c,20,46),(0x2402294a238ddbb6d26932,20,49),(0x10162770f7360be46c2876,21,44),(0x124ab3f2652a75cde2d1cac8,21,46),(0x11f9dcf24aa5c5eb26362d4,22,44),(0xf70d7dc01f717ddc9e65f28,22,48),(0x12fbe890c8ccdb9e6853b38,22,49),(0x2ae224997afbeda2f75e140,22,50),(0x9016b1b8009dfd1284a8014,23,46),(0x7540821190746f1f3f6a9ac,23,48),(0x127f8384cf76193eb4e5628,24,24),(0x10dcc4ec33dc14aafaec7d0,24,26),(0x23e7286a9c0f8bbbcd3c38,24,30),(0x5179fe488706cbee31294b0,24,49),(0x2f1efc25797b431f1ac34c0,25,27),(0x527c14f87a59a409e02308,25,43),(0x168621c995672c42b86e07c,25,47),(0xeba3ea2a94e4d89f116e8,26,43),(0x880dc8b6a836e7866588c8,26,44),(0x4e0b96885bb66850bb898ba,26,49),(0x2ab33eb59c3b20a775b4b2c,26,50),(0x51f322128037818fb567e6,27,44),(0x6498c0c75e3bc57336bf264,27,45),(0x90ae900cc2b4866df5d489a,27,49),(0xf72e268e2144f49229dae8,28,36),(0x5bd625155abc5b2e845988,28,44),(0x4f505d05af6b88a1a18ec9a,28,49),(0x36f3b2e5a5d8c02f5117a98,28,50),(0x1c38a9e2caa13d2d5c28b40,29,29),(0xcfe46d3e49d6c177ca2cb8,29,30),(0x3a14f0b1093c1ed545b6778,29,33),(0x647beecd3e5a47f6e7c016,30,44),(0x4ffbf11086a4130d597f34,31,38),(0x70928e36a4b40034c753bc,31,43),(0xe08ca99728f4e640196e94,31,49),(0x6141b003774af6fb2a11adc,33,46),(0x210e7a306f4b4cbdf048550,33,49),(0x7bbe08e3678e6193538b10,34,40),(0x2d0e7cddf3e6044b4eb995c,36,38),(0xba3d25c9c8bf6c0eb3560c,36,41),(0x58c237c9ecaaf6c608fdf,38,44),(0x873809c7c1c8c3078874e0,38,46),(0xa8d8793257624c28ea09b,38,49),(0x1f326fe6acc611071e6e0,40,44),(0x4cf9b4ebefc82d2555f14e,40,48),(0x3ce212611c458cb6262154,40,49),(0x5762e62773ea0160bbc7d6,40,50),(0xb786c6a66aee769e88f16,41,44),(0x3f71fde71558bc989a6f60,41,46),(0x654670e31b785a07a006a0,41,47),(0xc1573fa86ee9f62d05a72,43,44),(0x1e87e638ff16562b12d44f4,43,48)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 1
def width : ℕ := 112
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
theorem conclusion : AffineWireTree.Solves t116 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N116

namespace W113Vega13.C09.N117
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t117.length := ⟨by decide +kernel⟩
def p : Fin 10 → CachedRows.Data := ![⟨2,0x25c78bd26f7126ddc96,0x1100102111000,[.raw 2 0x17df57f 8 0x12d020c04012a02]⟩,⟨2,0xf3e966a8ab8baf3e84,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020130020b04]⟩,⟨2,0x6574a90114481ee8f90,0x101101210001,[.raw 2 0x375ddfd 25 0x5310a30052f0a2d1422021d041b0218021314130132020c04]⟩,⟨2,0x2857b0b5cdf9ee5004,0x1101210001,[.raw 2 0x3f5ddfd 34 0x130012f012e022408072c02de230420021e041a02160212019210480e040d02ed15]⟩,⟨2,0xd9573dabc8f45fb324,0x1010010201110,[.raw 2 0x1df7f57 25 0x132020c0405310a30052f0a2d1422021d041b021802131413]⟩,⟨2,0x22c91c931965c626404,0x110110201110,[.raw 2 0x35d7f57 29 0x1c82f01e12e192d012c092b5a1e0a1c141b0a1a01c81003f415013002]⟩,⟨2,0xcbdbc2d7153f241a58,0x11012000111,[.raw 2 0x3d77fd5 8 0x12a02012d020c04]⟩,⟨2,0x148c706da9712ad967a,0x1011012000111,[.raw 2 0x1d77fd5 27 0x2d30022c2d2a5f240121011d0118011703151314280e6417012d02]⟩,⟨2,0x47881dae1ad9775e04,0x1011010200111,[.raw 2 0x1d77fd5 31 0xf2e062b0a2501c822021b0a1630152e140413041108102e0e01ff19012d02]⟩,⟨2,0x3967ef25430c6b49eec,0x1000110121100,[.raw 2 0x1fd775f 56 0xa3219310a30022c012b78240a19221806150a111410040e6e19192e182c012b089a230a200a1e03b81d0a1c0a16141301f00e0a0d08fe19]⟩]
def pts : List (ProductTerm t117.length) := [(0x776b9fc49a7451a254c,2,24),(0x38c66825559cdbae510,11,17),(0xb6dc09df43d5fbc5918,11,31),(0x234b1469142baf4aeae,11,43),(0x2113d81fd9ca8a2ca500,11,47),(0x6da6c80634b535c685c,12,22),(0x2461797b1f970f7fb08,12,33),(0x6da21cafabb516278,13,44),(0x385c91c46c7b09b9ed4,14,14),(0x72d79f4554165f25b4,14,16),(0xed53eae4d981ee8d80,14,17),(0x3684858fc34bad59434,14,19),(0x7f137d41f3e938c8674,14,24),(0xa7d83e7d4edbe836d4,14,25),(0x272b2f10cfaf4fce2ec,14,27),(0x246401cf52514defd4,14,33),(0x299771942d2fa5731e,14,43),(0xa29ebf3f50a7d36386,14,44),(0x7c9614ada2c0b355ad2,14,46),(0x29a129982e62abe5498,15,36),(0x41b0bae0daa5a93e46,15,44),(0x383ca68ac74108c94e4,16,16),(0x18459e56d6e71c5f94c,16,17),(0x9e838f6af704223e2d0,16,36),(0x7f5181d16d360750e0,16,44),(0x25ebf28c04212aef620,17,24),(0x13fffaa3539f8c2a6f8,17,29),(0x12a28a3947560ce11cd0,17,36),(0x6567422c4d734f2428e,17,45),(0xbc14077f24a7237a6c,17,46),(0x7065c86ff841c88d8e,17,49),(0x41ff4ab2f8c064d44ac,18,34),(0x2d29fb4f9df0cbd3e5e,18,49),(0xe81683e62ac02e1bd0,20,44),(0x7b532bbb7e75bd79eb6,20,46),(0x38994048cdc6b1f8e8,22,44),(0x36a9cc9686c8c0a9936,22,49),(0x7065c86ff841c88d8e,23,49),(0x2cbf934ca038a972328,24,24),(0xbe51fe7be82d628180,24,26),(0x3de8ee74cf9375f56d8,24,31),(0xf82dfa6199a0f137308,24,36),(0x12de9c801a0c15a3d83a,24,48),(0x3426442f8b468e0c0ca,24,49),(0x16042fc36c9b75a0b218,24,50),(0x37ef749066e7d1b8a0,25,43),(0x2df155bd5d386340fee,25,48),(0x32fa7516d9aeb5f90,26,43),(0x32980306b23eec2934,26,44),(0x46ab15470a5a1f3ce2,27,44),(0x105ce00624c474adc2c,29,29),(0x2d4c8ec2cd20af4474c,29,31),(0xbc6539479016e13770,29,32),(0x1e07f77b89977438594,29,33),(0x380a8e6cd2e2ea2c140,29,36),(0x59e7494c235ab1f18,29,44),(0x2559053f6fe2b71b8e2,29,45),(0xaaec646a484b8decb44,29,50),(0x1eb82bcd35846adcbba,31,46),(0xcfaf12fa9a80597b9f2,31,49),(0xd12d861f5fe2ae0db34,33,36),(0x4706103443c1ab43c,33,44),(0x779cd1b96dd9c8b270,36,38),(0x3240c03630404a394fbc,36,46),(0x38552ff61aff012567e,37,47),(0x4c3d418d8898857fa77,37,50),(0x2fece50c615da3b21,40,44),(0x3e44c1f095ed3df370,40,48),(0x4cafdf745287f43a10,41,50),(0x11ac73650efbcefae,43,43),(0x4c76d9a2e11f99178,43,44),(0xa20f58094e521c61bf,43,45),(0x4795126887a5d221b4,43,49),(0x874d7f080823423d1,44,44),(0x167f52a26e475a7a424e,45,47),(0x14b43e31ddf5298ab08,46,48),(0xd810220136e75b29b55,46,50),(0xf064173248c18a816db,47,47),(0x24e7d3c5dcd627ce87ce,47,48),(0x1a17b57734eb211a532,47,49)]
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
theorem conclusion : AffineWireTree.Solves t117 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N117

namespace W113Vega13.C09.N121
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t121.length := ⟨by decide +kernel⟩
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2b5f73e92aa20f939cfc,0x1100102111000,[.raw 2 0x17df57f 8 0x12d020c04012a02]⟩,⟨2,0x966568b8660166980568,0x1102100111000,[.raw 2 0x17df57f 6 0x13202012a02]⟩,⟨2,0x18552d1d250b96b5a65d4,0x1101100112000,[.raw 2 0x175f5ff 10 0x132020131012d012a06]⟩,⟨2,0x20e63b7e9a78af2fc044c,0x100102111000,[.raw 2 0x37df57f 8 0x12d02012a020c04]⟩,⟨2,0xef509a7d08336eb54f8,0x100101211000,[.raw 2 0x37ddd7f 28 0x12d021430782f232e062b3225221b4a160614141314110e0e01ff17]⟩,⟨2,0xf56f277f85a7cd2babf4,0x1010010002111,[.raw 2 0x1df7fd5 10 0x131020132012d012a06]⟩,⟨2,0xb481e3ba5f6e1df642ac,0x1101001211001,[.raw 2 0x177dd7d 28 0x72c02de230420021e041a0216019412480e040d02ed13012e022404]⟩,⟨2,0x4c90a594b66acdb556fc,0x10211000111,[.raw 2 0x3df5fd5 8 0x12a022404013202]⟩,⟨2,0x77d1cd6ced2ad5a55bd8,0x1001010121100,[.raw 2 0x1f7775f 36 0x62c012602ac230a1a78183c0e02c50d1931192f322d012b012932240a211e1d0a0e6413]⟩,⟨2,0xf26babe0e7734be2f8ec,0x1000110121100,[.raw 2 0x1fd775f 54 0x1931192f232d012b3224061f06191e180611060f040e5a17192e182c012b089a230a200a1e03b81d0a1c0a16141301f00e0a0d08fe19]⟩,⟨2,0x8a8a3b82e7232c584558,0x1011010200111,[.raw 2 0x1d77fd5 28 0x1430782f232e062b3225221b4a160614141314110e0e01ff17012d02]⟩,⟨2,0x522b7604f78ef4762398,0x110101020011,[.raw 2 0x35ddff5 36 0x1931192f322d012b012932240a211e1d0a0e6413062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0xa1579152fd97efbdc538,0x110011200110,[.raw 2 0x35f5fd7 36 0x1be2f01c32e02f72d082b0a230220561e021902130211020f019c0e020d03901b013002]⟩]
def pts : List (ProductTerm t121.length) := [(0x11aaf633b2b090c825308,12,19),(0x117f6a1713a7de5e1400,12,25),(0x3ef28ca9e907f90a3be,13,44),(0x41cc76fd34f15e5f80898,14,14),(0xa23df0a6008ad280aa0,14,19),(0x9117cc05a8ad9a3cf670,14,24),(0x4938a2e653803a8d5db0,14,25),(0xee7a0db3c031552ec2e8,14,27),(0x8ff39b61c518a19a62fa8,14,36),(0xa3a666d9a5c645a53390,14,44),(0x48f8fed706fb325ebab8,15,27),(0xa975de1bbdf32f3f9bd0,16,27),(0x1cb7e41c6eb7c41431370,16,31),(0x5e763ab7cc1f39847394,16,44),(0xbfcd4c4b5a9481907438,16,49),(0x76bcbad46355a957f920,17,24),(0x19863a2e23b21640a5f8,17,29),(0x1cb44e379caaa91156f6,17,44),(0x659814dd3c167099ffe,18,44),(0x365012ed9869aa09bc70,18,48),(0x1d6fb4b141910e264458,19,44),(0x1a34f7f569d76efe6280,20,43),(0x4247a664616accab517b0,20,46),(0x193cbc3ae59b607246ba4,20,47),(0x12ccad170cc02cd300ad0,21,25),(0x101b42c1c3dfaa012aa20,21,29),(0x4f14f839f35d7b178eafc,21,47),(0x29e39024d67f14e8c48,22,24),(0x5bdb12af677416335e470,22,36),(0xdf25639a86f32b75960,22,47),(0x141872bb9dd3c2ef05bbc,22,50),(0x2b4a51228929e2860f64,23,43),(0x16af4d78d6f95a1c87528,24,24),(0x2777e20257a2f00e32600,24,35),(0x95240109ff6c1e8bb84,24,38),(0xb70d973fd0c092616a38,25,48),(0x81a7789609c40ef7ddc28,26,36),(0xb458be31b33e2774ffc,26,44),(0x28662a81a31bfc28b4168,26,47),(0x6bb89d53631470c971b8,26,50),(0x7c651f73900cfac1d0e8,27,27),(0x18a60c1313d68b57e290,27,31),(0x3124348fe4ced68fb580,27,43),(0x1ad7fc309dae11dcfa330,27,45),(0x291aeac6983e7cbcf47a4,27,47),(0xc0c4c74b582675db970,28,44),(0x1b0a68671e920f71d2868,29,29),(0x5d3680a63fa393175328,29,32),(0x13a008bdaa282a914eb8,29,43),(0xdffc05198434a06d2d98,29,45),(0x67c952b2c4215080b29c,29,47),(0x8633e9f8cdf724c6079c0,30,36),(0x4aa0cf11508267013f14,30,44),(0xc91ec0a3f0a21270bb0,31,31),(0x17071c5f3579afff990,31,43),(0x4603b7e2962a7826b1128,32,36),(0x2135dc47db5ca6efb94f8,33,45),(0x3d979d1059f755dc5dfd8,33,47),(0x741769748a132f0ea3ae,35,44),(0x239a77d1c234c013a4d4,36,38),(0x1a24b83cb4494129ff0a,38,42),(0x63c685bd936db7835c18,38,45),(0x338630b752c64d4dbefa,38,46),(0xc1847242d0454865b6,40,43),(0x6ee47eb36cbfdcee607c,40,45),(0x3add27dda61a17f78434,40,46),(0x2d281af035a34f958bb0,40,48),(0x2a338f52163fa8d7c390,40,49),(0x2bc16717a700ab6d8b66,41,42),(0x373cfbf7ae2a67335368,41,49),(0x978da3d83c805246443,43,44),(0x272072f01387c6a6b6a0,43,46),(0xa4b196776950b00741c,43,48),(0xaa115fd993704d92b58a,43,49),(0x338d70a32e69738cf39,44,44),(0x24c7d664213343f507da,44,50)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t121 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N121

namespace W113Vega13.C09.N122
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t122.length := ⟨by decide +kernel⟩
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1de3b33069a80e37f0,0x1101102111000,[.raw 2 0x175f57f 10 0x12d020c020906013202]⟩,⟨2,0x3b2ee861c9f16c678,0x1001100111002,[.raw 2 0x1f5f57f 8 0x130020132020b04]⟩,⟨2,0x6f7b696a0d238f3b0,0x101102111000,[.raw 2 0x375f57f 10 0x12d0209040132020c04]⟩,⟨2,0x15c41d6d5bb31b5350,0x1010010002111,[.raw 2 0x1df7fd5 8 0x13102012d020904]⟩,⟨2,0x2279203f35c3b7cc0,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12a020c04012d02]⟩,⟨2,0x791fbe7cb35b019b8,0x101101211001,[.raw 2 0x375dd7d 23 0x322e232d012c012b0a1f041c0e1b041a2c125f13012f02]⟩,⟨2,0xb84b4c82c36d2fc20,0x1000110121100,[.raw 2 0x1fd775f 54 0x1931192f232d012b3224061f06191e180611060f040e5a17192e182c012b089a230a200a1e03b81d0a1c0a16141301f00e0a0d08fe19]⟩,⟨2,0x8b6d86a527e41dae8,0x110101020011,[.raw 2 0x35ddff5 36 0x1931192f322d012b012932240a211e1d0a0e6413062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0xbc93445e02b17bfd8,0x111001020011,[.raw 2 0x357dff5 54 0x192e182c012b089a230a200a1e03b81d0a1c0a16141301f00e0a0d08fe191931192f232d012b3224061f06191e180611060f040e5a17]⟩]
def pts : List (ProductTerm t122.length) := [(0x755bcbf742f9326a9c,1,47),(0x611b3dc7d6134fae0,7,43),(0x133a189f8710412fd90,9,47),(0x7c181f7ebb28e0a40,11,16),(0x522169b6c598cd770,11,31),(0x1158d3050807d941200,11,36),(0x1f389192277d1ae1750,11,49),(0x1f334124214daeee,13,44),(0x2b97b929d2b4a48cd8,14,19),(0x24fc26176fe936c6a0,14,24),(0xb650de1890e5a85c4,14,37),(0xc160da77bfcc8d6c,14,41),(0x8691c94104e81b20,14,44),(0x1dea4e3a613858230,16,17),(0x130dbe607c1c09678,16,43),(0x284651d78a06da570,16,44),(0x89643e605c15e08e9c,16,45),(0x35a6f342ca1fdc1738,16,49),(0x3b2b7428220918190,17,20),(0x811eafc4f315c1210,17,24),(0x62b9d4e63c27fd580,17,29),(0x8d3c3ac326fa6eda,17,44),(0x34440152a7f4dab3e0,17,45),(0xab5024da75562c56c,17,47),(0x1639ab8b4d1e99e1b0,18,19),(0x3f4466d1381ee473f4,18,37),(0x821805f351f935a46,18,44),(0xe9687f8be45fda6dc,18,45),(0xe7de75a9a964b766c,18,48),(0x101585807104e0ac4,19,44),(0x3df7be4b73c7d896c0,19,47),(0x38a8383acccf16d178,19,48),(0x18dc3c6215c6b79f70,20,34),(0x2e279c609348f8f768,20,47),(0x12a22d697d6fb391f0,22,37),(0x1ffa08b2d4b53c9c4,22,44),(0x7c181f7ebb28e0a40,23,34),(0x1b0bd8f11c6b595ba0,24,24),(0x30a15e3124af9fa8,24,38),(0x8ed257cd048a56d5c8,24,45),(0xaf96014c3e64cc3e0,24,46),(0x437f24e9b1a67fa48,24,47),(0x44ea31c826880386d0,24,50),(0x9bfddaa6f5efd240,25,43),(0x21b90eb69040759c0,25,48),(0x7b572cdfe1dcbc50,26,44),(0xe451f52be002f5f48,27,36),(0x1447814fbfaba8d01c,27,37),(0x26e8af7d6b70524a0,27,43),(0x1e4ab6505a6c14bbe0,27,47),(0x23175c51b5e6239590,29,29),(0x1e64dadeb6edc3c90,29,32),(0x1c1b2dee03037317d0,29,35),(0xb7d00ebd2e3c293768,29,45),(0x4601b3403260f8fb88,29,46),(0x4d08ba39bc174527f8,29,49),(0x410970cc30aebc81b0,29,50),(0x61641b7897521a2cd0,31,36),(0x1345f3cc8ae19429670,34,36),(0x28c572a1de4e2678,34,41),(0x643a667a6b41fadbfc,34,45),(0x3c7f514299b08fc2,35,44),(0x16696ee9a8c66c880,36,43),(0x314a9c57924b755060,36,46),(0x2e96bc1b3164c0d14,37,43),(0xce757687e768ab8488,37,45),(0x70bd281033aa2779fc,37,46),(0x511707445db46250,38,46),(0x4fb18127ce34145f8,41,49),(0x4d7d2ddd7ba4747d,43,44),(0x44321b7663750268a,43,45),(0x67acb5af259aecb,44,44),(0x65c5ac4d2fc7b85ee,44,47),(0x3fe9d84f06a3b20f7a,45,45),(0x1ea740863f9bd4f122,45,48),(0x3fda8d9d80b012fdf6,46,47),(0x78e7530f0b7eaf4d2a,46,48),(0xa1ee4133c826338d00,47,48),(0xb1bdd3d00fb6a9921c,48,48)]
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
theorem conclusion : AffineWireTree.Solves t122 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N122

namespace W113Vega13.C09.N123
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t123
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t123.length := ⟨by decide +kernel⟩
def p : Fin 8 → CachedRows.Data := ![⟨2,0x26a15f1fb98f5b3de6,0x101101210001,[.raw 2 0x375ddfd 10 0x131020004012f020304]⟩,⟨2,0xf0ae6f70f480151b8,0x1001100211001,[.raw 2 0x1f5fd7d 28 0x13002323101e12f01af2e02de2d012c092b32236e1e01aa0e03c213]⟩,⟨2,0x18805ba8038ee751b6,0x100102111000,[.raw 2 0x37df57f 8 0x12d02012a020c04]⟩,⟨2,0x77c0baa791b9f1a3c,0x1010010201111,[.raw 2 0x1df7f55 21 0x372f012c012b101f10160415101204104111013102]⟩,⟨2,0x111ce6673dcdf7fea,0x1001010121100,[.raw 2 0x1f7775f 43 0x62c012602ac230a1a78183c0e02c50d01962f4b2d022c032b0196240a211e1f5a1d1e12140e0a0d01fa17]⟩,⟨2,0x2d97758e2989477ea,0x11012000111,[.raw 2 0x3d77fd5 8 0x12a02012d020c04]⟩,⟨2,0x12a0dc62b3046c242,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12a020c04012d02]⟩,⟨2,0x13d87f020cd79579ae,0x1000110121100,[.raw 2 0x1fd775f 57 0x642f322d022c032b6424141f3c180a170a120a110a10140e01af19192e182c012b089a230a200a1e03b81d0a1c0a16141301f00e0a0d08fe19]⟩]
def pts : List (ProductTerm t123.length) := [(0x11e80ee905da956b3c,2,24),(0x2b395b2a71f61eb48,3,29),(0x68239357251de9fa8,6,29),(0x46245ee16e329dda0,7,43),(0x1384c5330075c2625c,11,18),(0xe6a1d7508475709cc,11,31),(0x45274770356415d20,11,43),(0x4c47aeea7a9a23ebcc,12,19),(0x493d3d9768fa026fde,12,46),(0x36c91ab91fc949db00,14,14),(0x154a5d041440d6a820,14,16),(0x8e3f5f34e5e41ed6c,14,17),(0x726ddc8f76d0dcbfc,14,18),(0x14eaddd11f9311cedc,14,23),(0x1a9efcaada4ddd687c,14,24),(0x1e6a6bb0cd0db5ac0,14,31),(0x7ac009f5d2763b668,14,33),(0x6da69b7d5733c83220,14,36),(0x341efd344a507116e,14,43),(0x4fbd2b0b80b9edf8,15,44),(0x7f59db339cde000c18,16,36),(0x2c055b30d10b94702,16,44),(0x3b86afafe27d88c3aa,16,45),(0xab12098e3ed4d5058,16,47),(0x7080c753f15f0177c,17,24),(0x6cc89f4e9d4bf47e8,17,29),(0x55c3c10bc8ff9543b4,17,36),(0x2251e5f86265c5278,17,44),(0x204fef592fd2dbdc14,17,49),(0x395e9f87e2c71e654,18,43),(0x62680f95b89d9f2bd8,18,49),(0x13b3f7ef0f9b19c68,19,44),(0x5c89a5e29f3231304,19,47),(0x2919d0468715600b8,20,44),(0x59d048cdf631b7f5da,20,47),(0x94e55920f9172e180,21,29),(0x5deac4e5e591897a,21,44),(0x278bacd4d1e81d2cf4,21,49),(0xae3421c22218e6b94,22,37),(0x127b622db5b98bcea,22,44),(0x1c13b3c807c1ff9ece,22,48),(0x18d7c2cdd0470f3190,24,24),(0x14e099ab11aaee09e4,24,31),(0x32cc73b977b948f7f8,24,35),(0x3c30dbbb6ea55e3a9a,24,42),(0x70e6dfce047ac3919e,24,45),(0x7b9f55837982b81272,24,47),(0xb99bb2bf6558855e,25,43),(0x28d53defc1735ac48,25,48),(0x130c44dbace2ff778c,25,49),(0x29429599fb05b3df58,26,36),(0x1bf0b99f7c77fbd70,26,44),(0xe23c50d34261ab36,27,44),(0x2641ec94f9fccef6,28,44),(0xd2c85baa781bf4300,29,29),(0x3d0524889a01b7ea0,29,33),(0x21abe9338e90cfb706,29,42),(0x4553479c954d4e5962,29,45),(0x51066f895a160c0bdc,29,47),(0x2a3adaa504e5899350,30,36),(0x611aad34aab91bbcc0,31,36),(0x367605e2e606af2cc,31,37),(0x5fc412cdb53572407c,31,49),(0x2ca924598ea1b4aae0,32,36),(0x231e40b4e322ec6ee,33,44),(0x9f6525bbb1ad23628,36,43),(0x1c812e982fb7419e98,36,46),(0x3c614f801cab8b0846,37,45),(0xe612868c560c703,40,43),(0x49d66d6cf4f33ab9,40,44),(0x15ce0cb83a8553da,40,48),(0x1431f67d95a1902c,41,44),(0x1ba80628fe2d2faf,43,43),(0x989ece407975f16f,43,48),(0xf07dda7f628b398cb,45,49),(0x62ffe15f0babf3df68,46,47),(0x171ca80254506bd3e3,46,48)]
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
theorem conclusion : AffineWireTree.Solves t123 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N123

namespace W113Vega13.C09.N125
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t125
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t125.length := ⟨by decide +kernel⟩
def p : Fin 19 → CachedRows.Data := ![⟨2,0xca86ecb488f9e9208,0x100102111000,[.raw 2 0x37df57f 8 0x12d02012a020c04]⟩,⟨2,0x12bff6b8857f4454e,0x100101211000,[.raw 2 0x37ddd7f 29 0x12d021431282f052e022b0a250e1b16160815021404130411020e5519]⟩,⟨2,0x56cdf459f885848a,0x100101211001,[.raw 2 0x37ddd7d 10 0x12d020004012e020c04]⟩,⟨2,0x166d0bc0b9b7c20478,0x1201100111000,[.raw 2 0x1f5f57f 8 0x131020130020004]⟩,⟨2,0x1f954827fa34045058,0x101101211001,[.raw 2 0x375dd7d 23 0x322e232d012c012b0a1f041c0e1b041a2c125f13012f02]⟩,⟨2,0xc715d5f1d02c7de0,0x1101200111000,[.raw 2 0x177f57f 8 0x13102012a022404]⟩,⟨2,0xa1d288cde4a91a8c0,0x1101001211001,[.raw 2 0x177dd7d 28 0x72c02de230420021e041a0216019412480e040d02ed13012e022404]⟩,⟨2,0x4774e5c11a8580bbc,0x1101100121000,[.raw 2 0x175f77f 31 0x131024b307d2f032c082b01af2a0129052664243c21141f32190a1802ac19]⟩,⟨2,0x188ef80b771de4a338,0x210011000110,[.raw 2 0x3df5fd7 8 0x130020131020004]⟩,⟨2,0x2f61ca79ed6cd738c,0x10110200110,[.raw 2 0x3dd7fd7 28 0x12e022404072c02de230420021e041a0216019412480e040d02ed13]⟩,⟨2,0x7236db60384bb95d8,0x10011200111,[.raw 2 0x3df5fd5 12 0x12f012d012a020008013102]⟩,⟨2,0x18ea96343160534d0,0x12011000111,[.raw 2 0x3df5fd5 6 0x12a02013102]⟩,⟨2,0x2795d468950f3f61c,0x10211000111,[.raw 2 0x3df5fd5 8 0x12a022404013102]⟩,⟨2,0x8438f9557844cc2a4,0x1001010121100,[.raw 2 0x1f7775f 43 0x62c012602ac230a1a78183c0e02c50d01962f4b2d022c032b0196240a211e1f5a1d1e12140e0a0d01fa17]⟩,⟨2,0x358ed37978e8bb518,0x11012000111,[.raw 2 0x3d77fd5 8 0x12a02012d020c04]⟩,⟨2,0x6cf5b8d99107c0b10,0x110101020011,[.raw 2 0x35ddff5 43 0x1962f4b2d022c032b0196240a211e1f5a1d1e12140e0a0d01fa17062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x7b106f4dcff2c92b0,0x1011010200111,[.raw 2 0x1d77fd5 29 0x1431282f052e022b0a250e1b16160815021404130411020e5519012d02]⟩,⟨2,0x4103eb7ca870e692c,0x1000110121100,[.raw 2 0x1fd775f 55 0x3230642f022c032b6424141f3c180a171e120a110a1001af173230192e182c012b07e8230a2003ae1d141c14161e1301e60e0a0d08fe19]⟩,⟨2,0x2598f7f32a4779aac,0x11010200111,[.raw 2 0x3d77fd5 10 0x12e020004012d020c04]⟩]
def pts : List (ProductTerm t125.length) := [(0x1b016bbf9a9fac5978,12,19),(0x15c7fce5bc925b2d68,14,14),(0x3d8837a6e7f964958,14,25),(0x49321ee8bc1273f4a,14,43),(0x1ffe4ec88402a81b8,14,44),(0xf19c141cb33aea68,15,43),(0xb812906f6c3ae7a6,15,44),(0x341c8d7b09255a9d8,16,16),(0x2405f22860bc86af68,16,31),(0x26e9e465ca955b968,16,43),(0x3b98f2f40dafa44d4,16,44),(0x8521d0eafabe455e4,16,49),(0x99d48b2143ef7b75c,17,45),(0x1cd7da163cbce72614,17,47),(0x261e33b9cd23c3f128,17,49),(0x1c8c4ec5449fa99d18,18,18),(0x12366bb44f6a293f2,19,44),(0x8d631ba136034e8a4,20,46),(0xdd862ed2dc4a922cb4,20,47),(0xff97068bf7b45ccd0,20,48),(0x7b106f4dcff2c92b0,21,25),(0x3f368089f1bf7ee768,21,29),(0x258929e96dbf708d4,21,43),(0x1e3a70c38bc66d5e,21,44),(0x219d557eaf710e50c,22,43),(0x3e961a0af958747fc,22,47),(0xd80b5dfcd4fd62cbc,23,46),(0x108d04cc511cc1e978,24,24),(0x3d8837a6e7f964958,24,25),(0x2b6927046463082050,24,46),(0xa1dc365b5cfcac698,24,47),(0x1d4949140b45aaa0a0,24,48),(0x4f0146a92811d82d8,25,29),(0x8f2887de73457cac,26,43),(0x3298861406104e36,26,44),(0x11b7ba839e5b651584,26,47),(0x313c0d692713a62b10,27,36),(0x31bf4c4cb79edfec8,27,43),(0x222906f8b78aa93990,27,48),(0x4bab695b054ea4bb90,28,36),(0x3b7924ab50828cc6,28,44),(0x8d631ba136034e8a4,28,45),(0x15b94ee9251aec8448,29,29),(0xe4afcd9799ff30bb8,29,30),(0x11790f02401873980,29,32),(0x12edbf093599286fd0,30,36),(0x1c865ed15ff1f4212,30,43),(0xd7b38496794dcd1a,30,44),(0x2234da2dcbf7be9e8,31,31),(0x51e8ca0f5263ea78,31,43),(0xa872a91a95b3fc30,31,44),(0x696bfd0aac2e7ceae0,31,48),(0x5a7e7190780da628d0,33,36),(0x62738c3e3ff56dbc,33,43),(0x23c9ccce907bc8b74,33,44),(0x3693b3504bd917f8fc,33,49),(0x2345412842c390574,36,38),(0x20649956f704e5a90,36,41),(0x13e8b2667cad14ac,38,45),(0x2291d91bbf139f44a,38,47),(0x176e7cb942253c406,40,42),(0x9295f3a2b7cf5366,40,46),(0x14aeed90ca9b3226,41,42),(0x431b3c1d872b65b8,41,44),(0x202e7b736a01c96f,43,43),(0x88f8dc7c34a37b1e,43,44),(0xc4c48e3c04fce8a3,43,48)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 2
def width : ℕ := 92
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
theorem conclusion : AffineWireTree.Solves t125 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N125

namespace W113Vega13.C09.N129
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t129
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t129.length := ⟨by decide +kernel⟩
def p : Fin 7 → CachedRows.Data := ![⟨2,0x1dbd6e7aa60f6f469874,0x1010010002111,[.raw 2 0x1df7fd5 8 0x13402012d020904]⟩,⟨2,0xdd4a8e09ca5b95b37b0,0x1101102111000,[.raw 2 0x175f57f 10 0x12d020c020906013102]⟩,⟨2,0x4e196a29a13075d5448,0x101102111000,[.raw 2 0x375f57f 10 0x12d0209040131020c04]⟩,⟨2,0xf3c4fd058fc327a2ae0,0x10012000111,[.raw 2 0x3df7fd5 10 0x13102012d020c020906]⟩,⟨2,0x113a59712c8e16dad34c,0x101101211001,[.raw 2 0x375dd7d 23 0x322e232d012c012b0a1f041c0e1b041a2c125f13012f02]⟩,⟨2,0xc395927f69d9e295484,0x110101020011,[.raw 2 0x35ddff5 38 0x19341930192f192d012b012832240a211e1d0a136415062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0xdee82fd06d70cc4b3a8,0x1000110121100,[.raw 2 0x1fd775f 58 0x4b3464307d2f4b2d012c092b01c8240a1f781832173211321003a9193230192e182c012b07e8230a2003ae1d141c14161e1301e60e0a0d08fe19]⟩]
def pts : List (ProductTerm t129.length) := [(0x81bd45aca2a51be03280,12,19),(0xc4ca98c8ff6a17cf02c,13,52),(0x4d7b6402dc367bbe218,14,14),(0xe1aa344cedae524db24,14,25),(0x158ed543d96e83eb780,14,44),(0x83187baac60b1df5e6e,14,48),(0x327f5f64b3e585e6c3c,16,19),(0x2cf89f3c9ed3a95eb010,16,36),(0x2515e9df07a5f2e2a28,16,44),(0x1adc1577024a97c1a950,16,45),(0x61e09428c48505b498,16,50),(0x459988e0e67ade70aac,17,24),(0x1d97e8e315beb21f6cc,17,44),(0x329cb50a6bc97f2dd64,17,48),(0x13045feae8e07ae9a548,17,50),(0x25004d262352ecc683a,18,40),(0x25ad5d071ebd041a73c,18,41),(0x20805508a3a0e90d80a,18,44),(0xc7c1beb7cec5857142a,18,50),(0x2e9c180f2a42127ebf24,19,47),(0x50fb1f339b773875dc0,19,52),(0x1bf5f599792aec2b7c,20,44),(0xa964a06fe66eb513adc,20,46),(0x433a8d0af34a0fb8e018,20,47),(0x4fa58e21be2b1950da0,21,29),(0x248e51a157f7727b748,22,29),(0xc3c12851890a0b6930,23,34),(0xb281e238c2976ace2fc,24,24),(0x1a460278c385e60adb0,24,32),(0x786c8b17f1f2220b69c,24,35),(0x1b680b2e3f4b1f24f00,24,38),(0x11d37b5537a20a28c172,24,46),(0x1e44d5a460ac87a72af8,24,48),(0x4849a9155a465bbef554,24,49),(0x37ca2fe2a8e85534f12,25,43),(0x178b06e98c087305fca4,26,36),(0x160332b622df1a5347b0,27,37),(0x9514712763eb5c6586,27,40),(0xf7d4a48eadb68b762a,27,43),(0x5906306cb2fd77b88656,27,47),(0x2b6b03e2b4695c8b1b30,27,48),(0xcc76e6ed92745900b54,28,29),(0x180693298730ebb8175c,29,29),(0x5fdf8b59aa00c47b85c,29,32),(0xc9c26ce9e8a0d6ebfc,29,44),(0x3a11300b52748a02f6c0,29,45),(0x22858ef7c3c62516fa02,29,46),(0x3ff995723155131af772,29,49),(0x211a431a184c777e2704,30,36),(0x147c80faf3c3e3d31628,30,47),(0x687643ea767959626c8,31,37),(0x20b2f9b8d9d2f0bc3bc6,31,48),(0x27028229f9242b271370,31,50),(0x7091e30e40187935eb0,32,36),(0x4140762ae3697b0e8c,32,44),(0x483ab264589f85658c6,32,50),(0x598466863f0398b0554,33,47),(0x95c377df3197a6b9e72,33,48),(0xd52b950fa5c3f175d4,34,41),(0x6ca55dd8df6d8b0e9cc,34,44),(0x6e1680652461e778aa,36,44),(0x46cc639250c7d9e4d842,36,51),(0x17986e53db4e3ce0b442,37,42),(0x5de5cb8da6a0ab4963,37,43),(0x73dbf7f7c91bb09d6b4,38,45),(0x309f079e2b983db144,40,43),(0x4cd4664665ad55201da,40,45),(0x72d8417ce518be2639d,40,46),(0x1480a63802632e4c25a,40,51),(0x248a389ca738f9ff449,41,45),(0x18f9baea0158564870d,41,51),(0x9f646e67c1d7d118b1f,41,52),(0x30a12406a5f69d9953,43,46),(0x33683133e6dc04e4e59,43,49),(0x92ad687932b12c61f9e,43,50),(0x4566e7a6afff9ec219,43,51),(0x13af23c1d9796374cb2,43,52),(0x7f5a1bb1ebe8c1b16e2,44,47),(0x2fe4241d8245f52b364,44,52),(0x95fcbd5fcaa57925560e,46,47),(0xb2ebae1df89f5e411e8,50,52),(0x9a7271a2faf63df00974,51,52)]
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
theorem conclusion : AffineWireTree.Solves t129 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N129

namespace W113Vega13.C09.N130
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t130
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t130.length := ⟨by decide +kernel⟩
def p : Fin 13 → CachedRows.Data := ![⟨2,0x11aab80efc62a3d9a0,0x1101102111000,[.raw 2 0x175f57f 23 0xf341430012c052508140213101202111e0c2d13013102]⟩,⟨2,0xddbcf3d5772253edc,0x101101211001,[.raw 2 0x375dd7d 21 0x5534012c012b181f041c041a141618125f11012f02]⟩,⟨2,0x23b0746940f11546c0,0x100102111000,[.raw 2 0x37df57f 8 0x12d02012a020c04]⟩,⟨2,0x1230a7667ea3cf5964,0x1100102111000,[.raw 2 0x17df57f 8 0x12d020c04012a02]⟩,⟨2,0x2fa976ea4bd7e4417c,0x101101210001,[.raw 2 0x375ddfd 23 0x2d340f31012b2822021f081b021510124111012f020304]⟩,⟨2,0x6e8ac472623bca274,0x1101001211001,[.raw 2 0x177dd7d 28 0x72c02de230420021e041a0216019412480e040d02ed13012e022404]⟩,⟨2,0xe5628a012056be768,0x1010010201110,[.raw 2 0x1df7f57 23 0x12f0203042d340f31012b2822021f081b021510124111]⟩,⟨2,0x790ca7052443d3524,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12a020c04012d02]⟩,⟨2,0x2038105b21d155faf8,0x10010201111,[.raw 2 0x3df7f55 23 0x14332831282d012b14272822021e1a1655110134020c04]⟩,⟨2,0x164299e8f17257d494,0x10012001111,[.raw 2 0x3df7f55 10 0x1310203040134020c04]⟩,⟨2,0xc6593ea3b9fc62e40,0x10012000111,[.raw 2 0x3df7fd5 23 0x131020f341430012c052508140213101202111e0c2d13]⟩,⟨2,0x27f3040f05d32018c,0x110101020011,[.raw 2 0x35ddff5 43 0x323001962f192d022c032b0196240a211e1f5a1d32120a0d01fa17062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x25394e4a0f984dbf54,0x1000110121100,[.raw 2 0x1fd775f 55 0x3230642f022c032b6424141f3c180a171e120a110a1001af173230192e182c012b07e8230a2003ae1d141c14161e1301e60e0a0d08fe19]⟩]
def pts : List (ProductTerm t130.length) := [(0x2424c7fec257c0b56,13,44),(0x44fb86c1b0993b8968,14,14),(0x23568288884fe6cb46,14,24),(0x121add1eec2dec30a0,14,25),(0x1773df859665b517e,14,44),(0xbbe5be101700a0d70,14,48),(0x4c2257e02536649504,15,36),(0x542c655093fa612df,15,44),(0x15fa4b5df8515cf3ac,16,36),(0x1edf16f377826e945,16,44),(0x1c2d72f7b9e2b61eda,17,24),(0x3fffabbabf1ecfc9f,17,44),(0xce31101e2327de684,17,52),(0x50a61d2100a9ce5ec,18,40),(0x17c336aee02450678,18,44),(0x18f5def9904876d4f4,18,50),(0x7a71d282d992ec68fc,18,52),(0x2d499f5e4664480890,19,36),(0x663af2ce591fa865,19,44),(0x18a59f648a2d4ef0e,20,43),(0x3e94a0c4f46930ffb,20,44),(0x7bbfd3c7c7dc3eb194,20,46),(0xf2ebe723c3bd7de630,20,47),(0x1108f6de33f3824bc6,21,24),(0x3a35299c023176a080,21,29),(0x1edb7161d22beed21e,22,24),(0x510e8fe7c0863cf18,22,40),(0x2aabb88184b36a06e,22,43),(0x9d232dcb823cd7977,22,44),(0x1185c1891082ce00bc,22,47),(0x135f1a7bef7d6b7ca2,23,24),(0x968ef7d600d935fc,23,46),(0x50f2e70a00be033ccc,23,52),(0x1f731b5b175906a1de,24,24),(0x547eae9d6cb4223216,24,35),(0xe16f3f943d54436c,24,38),(0x55ade6335539cbe89f,24,48),(0x3fbd212eb1954bcffb,24,49),(0x3c6fd223acf8ef0717,24,51),(0x70d7bceeb5837ec6c,25,43),(0xd3a4df92b7e79913c8,26,36),(0x3626c33ca807bdb184,26,47),(0x2a6f09e138d96226e0,27,48),(0x62f82bb5579ef8f3e0,27,49),(0xf48430d148df5cff0,28,36),(0x13d06ec32eaf42c108,29,29),(0x8ce587bca654aa238,29,32),(0x2d332f560175cd822,29,43),(0x4a3b7ba7f6f1639aa,29,44),(0x1af55b7675a91e14,30,43),(0x57d38cc1e54d271c10,30,50),(0x53a82f8cecb09f2ae,31,43),(0xcedff655794264e4,31,48),(0x5c1785fd730fd5149c,31,50),(0x28ba61b1f5d92a6fa0,32,36),(0x3d9398b3d739a0f04,32,50),(0x2bd1695ba68b8793f0,32,52),(0x13e757a93a52370838,33,36),(0x1cb3c376d3ed275f,33,44),(0x1343a7bec6db8d56bc,33,47),(0x2f5a340e6ad15f4454,33,50),(0x184d850ede1a1102fa,36,38),(0x513db391e777bccf4,36,41),(0x6bca591bdd159e59,38,44),(0x60c427a0a0b964144,38,49),(0xf60ec54cc6054ad2,40,45),(0x5ba7490a314182546,40,49),(0xb6431498d60ebcb70,40,51),(0x114f5beccdef9dbb4,40,52),(0x8afe8ff312bab76e,41,49),(0x160a0086d086962b4,43,46),(0x89f1676f0ab0cad75,43,48),(0xca8095ec5b7a2259e,43,51),(0x2b7c834860ccecf9,44,47),(0x8a802ebd8223bffca6,46,49)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 1
def width : ℕ := 92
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
theorem conclusion : AffineWireTree.Solves t130 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N130

namespace W113Vega13.C09.N131
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t131
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t131.length := ⟨by decide +kernel⟩
def p : Fin 21 → CachedRows.Data := ![⟨2,0x745d6119f522cb773e6,0x1001102111000,[.raw 2 0x1f5f57f 27 0x1330203040f311430052f142d012b0a231e220a1f021b100e4115]⟩,⟨2,0x40195dd179ebd296972,0x100102111000,[.raw 2 0x37df57f 25 0x12d0232332331012c012b0421061f04170a160e14260e5f15]⟩,⟨2,0x2274076734be30ea826,0x1100102111000,[.raw 2 0x17df57f 8 0x12d020c04012a02]⟩,⟨2,0x16feda0913a79619e7a,0x101101211001,[.raw 2 0x375dd7d 23 0x322e232d012c012b0a1f041c0e1b041a2c125f13012f02]⟩,⟨2,0x22d28931c1c77654114,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x133020132020004]⟩,⟨2,0x4d3f6fe461a2f83984,0x1001101210001,[.raw 2 0x1f5ddfd 10 0x1330200040132022304]⟩,⟨2,0x3606c791d29886597fe,0x100101211001,[.raw 2 0x37ddd7d 44 0xf312d2d012b28220a1f02151012410f50335f2f5a2e032c01a022021d0218041622140411400e040d028e19]⟩,⟨2,0x74efb33150020615ac6,0x10010201111,[.raw 2 0x3df7f55 28 0x19631192f192e7d2d032c022b02ac22321f5a1602ac130133020b04]⟩,⟨2,0x39f9d8dcf5575dceb7e,0x1101001211001,[.raw 2 0x177dd7d 28 0x72c02de230420021e041a0216019412480e040d02ed13012e022404]⟩,⟨2,0x146181a1031e55a4196,0x110010201110,[.raw 2 0x35f7f57 10 0x1320223040133020004]⟩,⟨2,0x24dfdc5d883808b67e0,0x110012001111,[.raw 2 0x35f7f55 25 0xd2c022b04a62301e61f1e1e0a160a12018c0e04f111013302]⟩,⟨2,0x9af6ba7df3deae3d68,0x110012000111,[.raw 2 0x35f7fd5 27 0xf311430052f142d012b0a231e220a1f021b100e41150133020304]⟩,⟨2,0x24fbdf523c04bca7e64,0x10012001111,[.raw 2 0x3df7f55 10 0x1310203040133020b04]⟩,⟨2,0x1923adb40e76f114770,0x1010012000111,[.raw 2 0x1df7fd5 10 0x131020c04012d020904]⟩,⟨2,0x1c4f3ddd60eff33b2ca,0x10012000111,[.raw 2 0x3df7fd5 29 0x131021e330f320f2e192d022c0a2504140413161204110610100e4b19]⟩,⟨2,0x152b58657caecc82fd2,0x11012000111,[.raw 2 0x3d77fd5 8 0x12a02012d020c04]⟩,⟨2,0x2fb54e625ad12143a70,0x110101020011,[.raw 2 0x35ddff5 43 0x1962f4b2d022c032b0196240a211e1f5a1d1e12140e0a0d01fa17062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x89ae2d02235c3534dc,0x1001010121100,[.raw 2 0x1f7775f 43 0x62c012602ac230a1a78183c0e02c50d01962f4b2d022c032b0196240a211e1f5a1d1e12140e0a0d01fa17]⟩,⟨2,0x15780d1f486a28bd60c,0x1000110121100,[.raw 2 0x1fd775f 57 0x642f322d022c032b6424141f3c180a170a120a110a10140e01af19192e182c012b089a230a200a1e03b81d0a1c0a16141301f00e0a0d08fe19]⟩,⟨2,0x1fe8c28631dea2a034e,0x111001020011,[.raw 2 0x357dff5 57 0x192e182c012b089a230a200a1e03b81d0a1c0a16141301f00e0a0d08fe19642f322d022c032b6424141f3c180a170a120a110a10140e01af19]⟩,⟨2,0x843e55876c692bba4a,0x110121100,[.raw 2 0x3fd775f 40 0xf321e31052f052e282d012b1e22041f18183c13502f032c0221201d0216201202111e0e040d5513]⟩]
def pts : List (ProductTerm t131.length) := [(0x9b4b37036c2c9f572c,13,43),(0x11f62416ea98d56cdae,13,47),(0xb27a170b10c587561c4,14,14),(0x196f22b1798aa325b1c,14,24),(0x16684cf5588f13e17ba,14,44),(0x5e04bbaf85b29dc8a2,15,44),(0x263d28fd45e9921589c,16,16),(0xdaaf36844edb2967aa,16,44),(0xd4a591e35f755581eba,17,45),(0x238084c6881a1ef927c,18,18),(0x979639c6f364342610,18,40),(0x22ee3ed193a5708f8c,18,44),(0x6f881c4e3174320b448,18,45),(0x34c6474c01e64e4a104,19,29),(0xe2af5653d78a20e4c,20,43),(0xd280c62ec3b2600b1ac,20,46),(0xb8409510366e5864cd0,20,47),(0x20034472af81a3dbbb0,21,29),(0x2e947298563d2d7830,21,43),(0x83a30c19b7cffceef04,21,46),(0x1325a3fb920990a29bb8,21,50),(0x150ccb45c5febb6ba5b4,21,51),(0x10cba8df8d4642cea20,22,40),(0x7cec5229ca336755ec,22,41),(0x10073fc853aba2e8b96,22,43),(0x8f9199d1c34a0a133e,22,44),(0x1405882d342e3f75c0f4,22,47),(0xfdd06941a3001af553c,22,50),(0x5bbae884abdd7175c3c,23,46),(0x6cd9d11ae23970bf644,23,48),(0x83b29574189835b5c18,24,24),(0xd4854185168f0e030,24,38),(0xd33742f17b09cec1f38,24,48),(0x553b91c7f50b8bd392,25,43),(0x77418baec6f970db14,26,43),(0x39565f09a73d3f4c060,26,47),(0x1249b8fef3d0642400e,27,43),(0x235da572dec423d8abe4,27,48),(0x10c0fdf5dd5bacb6cbd2,27,49),(0x25ce8627b1b44713fac,28,29),(0x2b23bb118ecc6ad46e4,29,29),(0x204bf95240d6bd50230,29,30),(0x1744f5b383139dc2338,29,32),(0x253b22b8d1b8fc69ec,29,41),(0xa96cc99e0f44598b80,30,43),(0x1d8844b991497a3d66f4,30,50),(0x4b09a901e804e5cd650,30,51),(0xe80865a0bb47379ac0,31,40),(0x1720bc1cbf530d9d96a,31,43),(0x8e23344d7f1cf6d2b34,31,46),(0xac5a8ddcafbc3ff72b6,31,50),(0xc249f093d44467a76a,32,44),(0x5addd28359a61d5bf8,33,44),(0x4c7bb2594bad15a2b2,33,46),(0x11e3f475b7e6ae9be54a,33,47),(0x5884dc6caaad505cd2c,33,48),(0x11bd73b68d5f3720e514,33,50),(0x248df2fa47a5b57ac0,36,38),(0x2945d4eb1ce5faa5ec0,36,40),(0x19edf88c4c061ec1f,38,43),(0xbdf60bd360a711332,40,44),(0xc91d6da073b788a3b8,40,45),(0x14599a1a47969614c9,41,43),(0x5161215864b66042ed,41,49),(0x146c944b9387080929,43,44),(0x99a53bab9e4e37cc43,43,49),(0x2b3643e50cd9bdd15,44,44)]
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
theorem conclusion : AffineWireTree.Solves t131 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N131

namespace W113Vega13.C09.N134
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t134
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t134.length := ⟨by decide +kernel⟩
def p : Fin 13 → CachedRows.Data := ![⟨2,0x52b2b4c79a7fd745d0ee,0x1101102111000,[.raw 2 0x175f57f 10 0x12d020c020906013102]⟩,⟨2,0x81746623873119a0aea,0x100102111000,[.raw 2 0x37df57f 28 0x12d024b323c31022c32240421061f0a1d0a18041722143a0e019117]⟩,⟨2,0x18981fa48b87ada5a2a,0x101102111000,[.raw 2 0x375f57f 10 0x12d0209040131020c04]⟩,⟨2,0x385e2a20acb3cabf88ba,0x1001102111001,[.raw 2 0x1f5f57d 27 0x18732022c322404211e1f0a1d0a18041722142212019115013002]⟩,⟨2,0x69412c9743686b9cb758,0x101101211001,[.raw 2 0x375dd7d 23 0x322e232d012c012b0a1f041c0e1b041a2c125f13012f02]⟩,⟨2,0x47fb79dbd6afad6d56b0,0x110010201110,[.raw 2 0x35f7f57 23 0x13002220203060a320a24011d011b0118011401120a0f]⟩,⟨2,0x14ad24c5ea9a17598f88,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020132020b04]⟩,⟨2,0x378d37a2deeea6d6382e,0x110101020011,[.raw 2 0x35ddff5 43 0x323001962f192d022c032b0196240a211e1f5a1d32120a0d01fa17062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0xc79509039542bafcba6,0x1010012000111,[.raw 2 0x1df7fd5 10 0x131020c04012d020904]⟩,⟨2,0x249129b1bb16403e09fc,0x1011012000111,[.raw 2 0x1d77fd5 28 0x4b323c31022c32240421061f0a1d0a18041722143a0e019117012d02]⟩,⟨2,0x14367a38081213a60c64,0x10012000111,[.raw 2 0x3df7fd5 10 0x13102012d020c020906]⟩,⟨2,0x241b660d2668b2c68ea2,0x11012000111,[.raw 2 0x3d77fd5 8 0x12a02012d020c04]⟩,⟨2,0x3f4b7bc44f2b3f828e1a,0x1000110121100,[.raw 2 0x1fd775f 55 0x3230642f022c032b6424141f3c180a171e120a110a1001af173230192e182c012b07e8230a2003ae1d141c14161e1301e60e0a0d08fe19]⟩]
def pts : List (ProductTerm t134.length) := [(0x2feff06127315c3b82f8,11,22),(0x67d06b59e9e694c56cc,13,44),(0x84a3d8bdb594b4a59520,14,14),(0x35e357d1f384042f5490,14,19),(0x3f9446e27360b0a8fe4,14,22),(0xf3725b8fd65c96a70ce,14,43),(0xcd67acf44d38ecd87fe,14,44),(0x894daaad9f78e3fd88f8,14,47),(0x3c9d721778890e7c86c,15,44),(0x580bbc06ffc429ee89b4,16,34),(0x1c79114dc4c65152e7b8,16,44),(0x877cb2a4fe1cd739a078,16,52),(0x257d255db6034a9c7b96,17,52),(0x6612c4fbea328d91ada0,18,18),(0xb3cf9254f2e8656a2740,18,34),(0x15a504d1470c0f8cc4c,18,40),(0x92849efe4400fe2e9d0,18,44),(0xa49b6f803ab244bb76bc,19,34),(0x56406e75a4821f1bbfa,19,44),(0x557f90a415f6039cfe5a,19,50),(0x22e39ab8efd1efea820,20,24),(0x3aafdf2254ae8bd1b7d8,20,29),(0x17f63e42a42f9606dccb8,20,34),(0x1b1fcee77f4959f1bb9c2,20,47),(0x1682c07520b1af88ba1de,20,48),(0x2bcae2933cde56099e98,22,24),(0x1bb209d57d1138096050,22,29),(0xf04d8c0b02098acb9146,22,37),(0xb0e885554795ab10250,22,43),(0x5d00a9deab4b11dcd14,22,44),(0x108db11930acd5e3ebba,22,48),(0x99367dd5a071eaa17dac,24,24),(0x5d6773df3f4a9cee8c0,24,32),(0x29580a3f1e0e568ff2da,24,45),(0x106256bac1f4740d27ea,24,46),(0x206e7c01140029f50af20,24,49),(0x1889cf49a4456d72b9a1c,24,50),(0x2b561a22a8af93262d8,25,43),(0x242a39d1db9ea1aa3d8e,25,50),(0x275c12b5d43b82e9808a,26,52),(0x14f81fd8f194c622aac98,27,36),(0x441a9370ac872b208c,27,40),(0x2419a498ffda0f2f935a6,27,48),(0x2c24b66bebd0e8afaba,28,44),(0x547ae8f8bbc1e2100ee4,29,29),(0x5d6773df3f4a9cee8c0,29,32),(0x33cb43400bb9d92822c6,29,39),(0x332ccb245329258a552,29,44),(0x16a0542fe040987da90b2,29,45),(0x2e00a3ebc367413f2896,29,47),(0x130ffbd74c8416ddd335a,29,49),(0xe33bc713d293ab552bd2,29,50),(0x96b5d7f4d2a91b73b602,31,37),(0xfefda3f5c32a8b34796,31,43),(0xea0875041b4b4835a00,31,48),(0x10973ec9e0cd2f6b09f1c,32,36),(0x2a3e235d0fd0216ec5a,32,44),(0x996dacc72e67b0a31396,32,45),(0x11d444d29cbb9b792e74c,33,34),(0x24afaf41d55fe9d5a00,33,44),(0x57605f01f8e0d4b3b2b4,33,48),(0xc91944c28c186e714826,33,52),(0xb7eaea5906e90ac8d80,34,41),(0x1f518cc8652fe3861a422,34,52),(0x13d1dd376e1db4ebcc58,36,38),(0x40a8534615cc68945f,40,43),(0x8a864eacf9e6d05b5f,43,43),(0x100473433488025ed62,43,44),(0x12136cbd29d670801794,43,46),(0x1ed3b0e150c241df011e,43,48),(0x11727e60568df8727fb,43,49),(0xe4a91393bb92e5a5e50b,45,52),(0x2bc4558be8789a6465c3,46,47),(0x84a31358138d84a759aa,47,51),(0x6e0b12c6f20af9021257,50,50)]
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
theorem conclusion : AffineWireTree.Solves t134 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N134

namespace W113Vega13.C09.N135
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t135
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t135.length := ⟨by decide +kernel⟩
def p : Fin 15 → CachedRows.Data := ![⟨2,0x8049aea305b420da994,0x1101102111000,[.raw 2 0x175f57f 10 0x12d020c020906013102]⟩,⟨2,0x393a7bfc7c61b7aad08,0x1100102111000,[.raw 2 0x17df57f 8 0x12d020c04012a02]⟩,⟨2,0x2d29d4e20db88408752,0x1001102111001,[.raw 2 0x1f5f57d 27 0x18732022c322404211e1f0a1d0a18041722142212019115013002]⟩,⟨2,0x98e02131cdf123251a8,0x101101210001,[.raw 2 0x375ddfd 37 0x1aa34282d012b14250182246e22141d2c1b141808131c12081101e60b02891b012f020304]⟩,⟨2,0x1a027ee18f129dbb8d0,0x101102111000,[.raw 2 0x375f57f 10 0x12d0209040131020c04]⟩,⟨2,0x3ad4efd3e427530f49c,0x1001101210001,[.raw 2 0x1f5ddfd 23 0xa320a24011d011b0118011401120a0f01300222020306]⟩,⟨2,0x57199df30169bd364b4,0x1010010201110,[.raw 2 0x1df7f57 37 0x12f02030401aa34282d012b14250182246e22141d2c1b141808131c12081101e60b02891b]⟩,⟨2,0x2f7b0b3a84868b70716,0x1110010201110,[.raw 2 0x15f7f57 41 0x72c02de230420021e041a02160212019210480e040d02ed150a340a24011d011b0118011401120a0f]⟩,⟨2,0x16acbb1c70b29183ce4,0x1010012000111,[.raw 2 0x1df7fd5 10 0x131020c04012d020904]⟩,⟨2,0xa1fde376c28d7e16fa8,0x110101020011,[.raw 2 0x35ddff5 43 0x323001962f192d022c032b0196240a211e1f5a1d32120a0d01fa17062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x16b310e77ec685c0bfc,0x10012000111,[.raw 2 0x3df7fd5 10 0x13102012d020c020906]⟩,⟨2,0x2dcfc4dbc0418bc8b6,0x110010201110,[.raw 2 0x35f7f57 23 0x13002220203060a320a24011d011b0118011401120a0f]⟩,⟨2,0x6be47a9402da8ac7468,0x11012000111,[.raw 2 0x3d77fd5 8 0x12a02012d020c04]⟩,⟨2,0x4a895bcb1c47877f4fa,0x1000110121100,[.raw 2 0x1fd775f 55 0x3230642f022c032b6424141f3c180a171e120a110a1001af173230192e182c012b07e8230a2003ae1d141c14161e1301e60e0a0d08fe19]⟩,⟨2,0x10c9a1d2ad081fdd9a0,0x111001020011,[.raw 2 0x357dff5 55 0x3230192e182c012b07e8230a2003ae1d141c14161e1301e60e0a0d08fe193230642f022c032b6424141f3c180a171e120a110a1001af17]⟩]
def pts : List (ProductTerm t135.length) := [(0x20c4b5e8c61c570061e,7,43),(0x848c98ea3a7df1a2df8,11,17),(0x6ce25e360afcbc9f810,11,32),(0x4f19b49c7bb92af44f0c,12,19),(0x3200147f792c8dc62c,12,41),(0x2813174df166201792c,12,44),(0x368f5d4649c262dbf9f2,12,46),(0x23c073ff06d83a6804,13,44),(0xd4da9bb3b4ea20ec8c4,14,14),(0x2bfbf3b70160336fd58,14,20),(0x386cb2965938c9c6fcc,14,24),(0x376133e4694d624debc,14,25),(0x2385fd36ae99ce9da1e,14,43),(0x1eee7a89b1d8d69d66c,14,44),(0x721ed26a5967c352a9c,14,46),(0x531e7bb56d94fb236b8,15,36),(0xafb193f05e4259c078,15,44),(0xbe62f6a72e733dd15f8,16,16),(0x318b7721798911732a8,16,29),(0xe414c0be3c40bb79d28,16,36),(0x353add2fdfd124153b8,16,44),(0x4c8f7afe1a797f6fff0,17,45),(0x824ebd78311dd84ebdc,18,18),(0x1acd9bc4142d0f53960,18,34),(0x115fbb52bd43f941facc,18,37),(0x14be334aca5e1b9058a,18,44),(0x54b3815589184604fe4,18,52),(0x44c8f2936f3046ad18c,19,34),(0xa3bca934092a6246e0,20,29),(0x236338f339e5a4e9f04,20,34),(0x5483763fe801fd42f8e,20,37),(0x17294b5c5ad9e307918,20,44),(0x2db461a985a434cc2b3a,20,47),(0xc8f80d90e658aa7ddf4,20,48),(0x1758eba371c516afa18,21,34),(0x43e804b87d7c7643f68,22,24),(0xfbc756c14c75dc92610,22,29),(0xf7e96e06f1bbf52c746,22,37),(0x80ffeb532d76618dc38,23,34),(0x74b7c55abd2217f3db6,23,52),(0x112a8f8c0aaefde962dc,24,24),(0xf8bd04a4b729337c434,24,31),(0x35f00e7fdb24802402,24,43),(0x15b86c6681fae515c716,24,48),(0x8a2ccb45b684918f95a,24,49),(0x396f29bed9662b3d8258,24,52),(0x6f560140f688c2ae6c,25,43),(0x1d5e124b55d55dccc8e,25,50),(0x20a008970bc35f7da760,27,36),(0x6774ef24ca575c8908,27,40),(0x3fe60c941eaa0cfc6138,27,48),(0xe7f8c9686cca6c519a8,29,29),(0x98381a024c46593ad8,29,44),(0x41766e5db6aea3d84abe,29,45),(0xfc866b773da64c6fe46,29,47),(0x32d92d6cbf90e2a8f48e,29,49),(0x2a70535a7c36e8ec0ca,31,37),(0x65674253ae676a7958,31,40),(0x14292bb44c024107e20,31,43),(0x1c69a50560e38e1c4b2c,32,36),(0x278e92c7b8ee21a55f4,32,48),(0x7c4c3dd38151e03038,33,44),(0x4a2ba83363e9c0b0158,34,43),(0x526d443d92cdea96096,36,38),(0x345bdc0bc55ffa90c8f0,36,48),(0xca369d7bf7e325f05,40,44),(0x4f11402dd2c5c13cc8,40,52),(0x1841761f5db13c42d,43,43),(0x18243ace546a37b87f,43,44),(0x1a46489c3f12c06b754,43,48),(0x118da5137a7eaff48d,44,44),(0x3225e698b636db1d8e0,44,50)]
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
theorem conclusion : AffineWireTree.Solves t135 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N135

namespace W113Vega13.C09.N136
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t136
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t136.length := ⟨by decide +kernel⟩
def p : Fin 18 → CachedRows.Data := ![⟨2,0x30a09b33ebd3fdf4ec2,0x1101102111000,[.raw 2 0x175f57f 10 0x12d020c020906013102]⟩,⟨2,0x3554096157bbb6a6db6,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020132020b04]⟩,⟨2,0x6f14dc39db850e72b4c,0x1001102111001,[.raw 2 0x1f5f57d 26 0x3c324b31022c322404210a1d0a18041722144012019115013002]⟩,⟨2,0x3185e8fb3145aa799c,0x101102111000,[.raw 2 0x375f57f 10 0x12d0209040131020c04]⟩,⟨2,0x26e659e3d80fdff4e5e,0x100102111000,[.raw 2 0x37df57f 28 0x12d023c324b31022c322404210a1d0a180417221406123a0e019117]⟩,⟨2,0x2ee474f88f4933be794,0x101101211001,[.raw 2 0x375dd7d 23 0x322e232d012c012b0a1f041c0e1b041a2c125f13012f02]⟩,⟨2,0x13e0779444cfb78a6bc,0x110112001110,[.raw 2 0x35d7f57 29 0x3230232d022c0a251e241e1f061d06181614041304110e0e6919013202]⟩,⟨2,0x538702f8e2cf756df08,0x121101010001,[.raw 2 0x375ddfd 36 0x5a3331a2c032b04280a2102ac1d0a1c02981b0a1401fa121e110a0e06a019012f020304]⟩,⟨2,0xa7384d07bb927eb0bc,0x100101211000,[.raw 2 0x37ddd7f 25 0x12d021e33192e022b0a1b1e1608150a141413080f0a0e7d15]⟩,⟨2,0x1ed70c3fdc58a6a52fe,0x1001002110001,[.raw 2 0x1f7f5fd 29 0x132023230232d022c0a251e241e1f061d06181614041304110e0e6919]⟩,⟨2,0x5ea231f8dd443c5e900,0x1001001210001,[.raw 2 0x1f7ddfd 27 0x13202192e192d092c012b0390225a1e0a1c641b0a1a781003f415]⟩,⟨2,0x1440f5e67b11684f9c2,0x110010201110,[.raw 2 0x35f7f57 23 0x13002220203060a320a24011d011b0118011401120a0f]⟩,⟨2,0xa2035c747c646c4b4a6,0x10012000111,[.raw 2 0x3df7fd5 10 0x13102012d020c020906]⟩,⟨2,0x194746bdbdae3afdb64,0x1120101010001,[.raw 2 0x17dddfd 37 0x4bf33152c012b022808fe24142101e61d01dc120a1101dc0e0a0d640c04f119012e020304]⟩,⟨2,0x480c074b865dca63c4a,0x110101020011,[.raw 2 0x35ddff5 34 0x19633062c01290a213c1f3c1d3c1301af0f062c012602ac230a1a78183c0e02c50d]⟩,⟨2,0x188424ac7804a15a736,0x1020010101110,[.raw 2 0x1ff7757 36 0x12f02030405a3331a2c032b04280a2102ac1d0a1c02981b0a1401fa121e110a0e06a019]⟩,⟨2,0x17f359917cb306646fa,0x1001010121100,[.raw 2 0x1f7775f 34 0x62c012602ac230a1a78183c0e02c50d019633062c01290a213c1f3c1d3c1301af0f]⟩,⟨2,0x870c09e452dbda41282,0x1020010101100,[.raw 2 0x1ff775f 25 0x13302030401290a21201d051c051b051a05140511050d6913]⟩]
def pts : List (ProductTerm t136.length) := [(0xfa4882e5d46d36b8b4,7,43),(0xdd9ed8d39e4395df02,11,43),(0x407b7fd9d0d9830420c,13,22),(0x7f542ee239e56e6dc0,13,44),(0x7a8112c173247811e9c,14,14),(0x5a226a1d911c273f1b4,14,18),(0x1a71185be88fc665638,14,22),(0x150bfd985952c294078,14,24),(0x24fd5db7d188cf9264c,14,26),(0x252ab21e7c9155c3f0e,14,43),(0x6f1a12c8f5b6ce85e,14,44),(0xd40810f6cdb1dcc16c,15,44),(0xcec71fa3875ed2ab164,16,16),(0x5a0b4685744fffc644,16,17),(0x52a2c2aa0e771d70530,16,31),(0x8be1ab8d2941aa77ea,16,43),(0x8a3f366e79ec9b41b2,16,44),(0x893d71a8857d67f1004,18,18),(0x340342b40c0008b378,18,25),(0x8c2c3f8815783a7cf4,18,40),(0x3dc2b568a56d113114,18,44),(0x225bfd9bc8247cf9e54,18,50),(0x6f0049d9d6d5c71ffb6,18,51),(0x547e76a6585a7a2018,19,19),(0xfb4a6713c657a57a60,19,44),(0x2014c04f3101f5404b8,20,46),(0x918476651b611b69300,20,51),(0x5103d799ec45a13e708,21,24),(0xb5de5346cbccc25fbc,22,25),(0x3a64757a31252ca742,22,40),(0x9ae4469cac43500e4,22,41),(0x8275c44a2ca16b18dd6,22,51),(0x34d65db69535da5697c,24,26),(0x606dff353f8fd138754,24,32),(0x4c1723ad1919eaba8a,24,38),(0x13072d8963095ea745e,24,43),(0xaf32b15b37660d3653a,24,46),(0x985fe76659353c2ca90,24,48),(0x9d03adefdc191b6d84,25,43),(0x397df843e73f28bb250,25,50),(0x9ebbbc7c4529e1d64,26,43),(0xd33c289fdce231503c,26,51),(0xaa89eea9d85a0f95ac4,27,27),(0x948cd64a07ae9dc338,27,29),(0x525e68e71fc1f16e18,27,38),(0xca7d2a23f7d589f3a6,27,41),(0x1cc56243a18c3eff4b2,27,44),(0x1b72ba1f7e07ebcb5a6,27,46),(0x353a19141630e3203552,27,48),(0x1247f9bf01b40f0b2e9e,27,49),(0x998a7c43c6db2d26ee,28,44),(0x8b28640370ebc739d0c,29,29),(0x60b95ecc2a3dc9d9668,29,31),(0x606dff353f8fd138754,29,32),(0x397df843e73f28bb250,29,49),(0x9c58eab98f72a6403c,31,43),(0x1bf1aabc46d5b5dc5aa,31,44),(0x1215e9913915d788561c,31,51),(0x8637d96976c752c08,32,36),(0x1e1b4d12cc411fd6450,32,45),(0x572a10023e01f837e8,33,44),(0x4bf6b88b844f6702492,33,48),(0x3406e36f704d3c301c4,36,38),(0x567c8c2aafa5ae409,40,43),(0x544f491313a1d38dc,40,44),(0x5bfcc06ca531dac508,40,50),(0x302bae847a01cc8a08,41,46),(0x728f195b579149549e,41,49),(0xa95767dc36f275061,43,43),(0x10e8d68c16bb3d471f,43,44),(0xfdf56fbc1ce1ef549d,43,48)]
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
theorem conclusion : AffineWireTree.Solves t136 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C09.N136

namespace W113Vega13.C09
open FlatCases
theorem solve4 : AffineWireTree.Solves t4 goal := N4.conclusion
theorem solve8 : AffineWireTree.Solves t8 goal := N8.conclusion
theorem solve9 : AffineWireTree.Solves t9 goal := N9.conclusion
theorem solve7 : AffineWireTree.Solves t7 goal := AffineWireTree.combine t7 l7 goal solve8 solve9
theorem solve10 : AffineWireTree.Solves t10 goal := N10.conclusion
theorem solve6 : AffineWireTree.Solves t6 goal := AffineWireTree.combine t6 l6 goal solve7 solve10
theorem solve12 : AffineWireTree.Solves t12 goal := N12.conclusion
theorem solve13 : AffineWireTree.Solves t13 goal := N13.conclusion
theorem solve11 : AffineWireTree.Solves t11 goal := AffineWireTree.combine t11 l11 goal solve12 solve13
theorem solve5 : AffineWireTree.Solves t5 goal := AffineWireTree.combine t5 l5 goal solve6 solve11
theorem solve3 : AffineWireTree.Solves t3 goal := AffineWireTree.combine t3 l3 goal solve4 solve5
theorem solve19 : AffineWireTree.Solves t19 goal := N19.conclusion
theorem solve20 : AffineWireTree.Solves t20 goal := N20.conclusion
theorem solve18 : AffineWireTree.Solves t18 goal := AffineWireTree.combine t18 l18 goal solve19 solve20
theorem solve21 : AffineWireTree.Solves t21 goal := N21.conclusion
theorem solve17 : AffineWireTree.Solves t17 goal := AffineWireTree.combine t17 l17 goal solve18 solve21
theorem solve22 : AffineWireTree.Solves t22 goal := N22.conclusion
theorem solve16 : AffineWireTree.Solves t16 goal := AffineWireTree.combine t16 l16 goal solve17 solve22
theorem solve25 : AffineWireTree.Solves t25 goal := N25.conclusion
theorem solve26 : AffineWireTree.Solves t26 goal := N26.conclusion
theorem solve24 : AffineWireTree.Solves t24 goal := AffineWireTree.combine t24 l24 goal solve25 solve26
theorem solve28 : AffineWireTree.Solves t28 goal := N28.conclusion
theorem solve29 : AffineWireTree.Solves t29 goal := N29.conclusion
theorem solve27 : AffineWireTree.Solves t27 goal := AffineWireTree.combine t27 l27 goal solve28 solve29
theorem solve23 : AffineWireTree.Solves t23 goal := AffineWireTree.combine t23 l23 goal solve24 solve27
theorem solve15 : AffineWireTree.Solves t15 goal := AffineWireTree.combine t15 l15 goal solve16 solve23
theorem solve31 : AffineWireTree.Solves t31 goal := N31.conclusion
theorem solve34 : AffineWireTree.Solves t34 goal := N34.conclusion
theorem solve35 : AffineWireTree.Solves t35 goal := N35.conclusion
theorem solve33 : AffineWireTree.Solves t33 goal := AffineWireTree.combine t33 l33 goal solve34 solve35
theorem solve36 : AffineWireTree.Solves t36 goal := N36.conclusion
theorem solve32 : AffineWireTree.Solves t32 goal := AffineWireTree.combine t32 l32 goal solve33 solve36
theorem solve30 : AffineWireTree.Solves t30 goal := AffineWireTree.combine t30 l30 goal solve31 solve32
theorem solve14 : AffineWireTree.Solves t14 goal := AffineWireTree.combine t14 l14 goal solve15 solve30
theorem solve2 : AffineWireTree.Solves t2 goal := AffineWireTree.combine t2 l2 goal solve3 solve14
theorem solve43 : AffineWireTree.Solves t43 goal := N43.conclusion
theorem solve44 : AffineWireTree.Solves t44 goal := N44.conclusion
theorem solve42 : AffineWireTree.Solves t42 goal := AffineWireTree.combine t42 l42 goal solve43 solve44
theorem solve46 : AffineWireTree.Solves t46 goal := N46.conclusion
theorem solve47 : AffineWireTree.Solves t47 goal := N47.conclusion
theorem solve45 : AffineWireTree.Solves t45 goal := AffineWireTree.combine t45 l45 goal solve46 solve47
theorem solve41 : AffineWireTree.Solves t41 goal := AffineWireTree.combine t41 l41 goal solve42 solve45
theorem solve48 : AffineWireTree.Solves t48 goal := N48.conclusion
theorem solve40 : AffineWireTree.Solves t40 goal := AffineWireTree.combine t40 l40 goal solve41 solve48
theorem solve51 : AffineWireTree.Solves t51 goal := N51.conclusion
theorem solve52 : AffineWireTree.Solves t52 goal := N52.conclusion
theorem solve50 : AffineWireTree.Solves t50 goal := AffineWireTree.combine t50 l50 goal solve51 solve52
theorem solve55 : AffineWireTree.Solves t55 goal := N55.conclusion
theorem solve56 : AffineWireTree.Solves t56 goal := N56.conclusion
theorem solve54 : AffineWireTree.Solves t54 goal := AffineWireTree.combine t54 l54 goal solve55 solve56
theorem solve57 : AffineWireTree.Solves t57 goal := N57.conclusion
theorem solve53 : AffineWireTree.Solves t53 goal := AffineWireTree.combine t53 l53 goal solve54 solve57
theorem solve49 : AffineWireTree.Solves t49 goal := AffineWireTree.combine t49 l49 goal solve50 solve53
theorem solve39 : AffineWireTree.Solves t39 goal := AffineWireTree.combine t39 l39 goal solve40 solve49
theorem solve60 : AffineWireTree.Solves t60 goal := N60.conclusion
theorem solve62 : AffineWireTree.Solves t62 goal := N62.conclusion
theorem solve64 : AffineWireTree.Solves t64 goal := N64.conclusion
theorem solve65 : AffineWireTree.Solves t65 goal := N65.conclusion
theorem solve63 : AffineWireTree.Solves t63 goal := AffineWireTree.combine t63 l63 goal solve64 solve65
theorem solve61 : AffineWireTree.Solves t61 goal := AffineWireTree.combine t61 l61 goal solve62 solve63
theorem solve59 : AffineWireTree.Solves t59 goal := AffineWireTree.combine t59 l59 goal solve60 solve61
theorem solve67 : AffineWireTree.Solves t67 goal := N67.conclusion
theorem solve68 : AffineWireTree.Solves t68 goal := N68.conclusion
theorem solve66 : AffineWireTree.Solves t66 goal := AffineWireTree.combine t66 l66 goal solve67 solve68
theorem solve58 : AffineWireTree.Solves t58 goal := AffineWireTree.combine t58 l58 goal solve59 solve66
theorem solve38 : AffineWireTree.Solves t38 goal := AffineWireTree.combine t38 l38 goal solve39 solve58
theorem solve72 : AffineWireTree.Solves t72 goal := N72.conclusion
theorem solve73 : AffineWireTree.Solves t73 goal := N73.conclusion
theorem solve71 : AffineWireTree.Solves t71 goal := AffineWireTree.combine t71 l71 goal solve72 solve73
theorem solve76 : AffineWireTree.Solves t76 goal := N76.conclusion
theorem solve77 : AffineWireTree.Solves t77 goal := N77.conclusion
theorem solve75 : AffineWireTree.Solves t75 goal := AffineWireTree.combine t75 l75 goal solve76 solve77
theorem solve79 : AffineWireTree.Solves t79 goal := N79.conclusion
theorem solve80 : AffineWireTree.Solves t80 goal := N80.conclusion
theorem solve78 : AffineWireTree.Solves t78 goal := AffineWireTree.combine t78 l78 goal solve79 solve80
theorem solve74 : AffineWireTree.Solves t74 goal := AffineWireTree.combine t74 l74 goal solve75 solve78
theorem solve70 : AffineWireTree.Solves t70 goal := AffineWireTree.combine t70 l70 goal solve71 solve74
theorem solve81 : AffineWireTree.Solves t81 goal := N81.conclusion
theorem solve69 : AffineWireTree.Solves t69 goal := AffineWireTree.combine t69 l69 goal solve70 solve81
theorem solve37 : AffineWireTree.Solves t37 goal := AffineWireTree.combine t37 l37 goal solve38 solve69
theorem solve1 : AffineWireTree.Solves t1 goal := AffineWireTree.combine t1 l1 goal solve2 solve37
theorem solve85 : AffineWireTree.Solves t85 goal := N85.conclusion
theorem solve86 : AffineWireTree.Solves t86 goal := N86.conclusion
theorem solve84 : AffineWireTree.Solves t84 goal := AffineWireTree.combine t84 l84 goal solve85 solve86
theorem solve89 : AffineWireTree.Solves t89 goal := N89.conclusion
theorem solve90 : AffineWireTree.Solves t90 goal := N90.conclusion
theorem solve88 : AffineWireTree.Solves t88 goal := AffineWireTree.combine t88 l88 goal solve89 solve90
theorem solve93 : AffineWireTree.Solves t93 goal := N93.conclusion
theorem solve94 : AffineWireTree.Solves t94 goal := N94.conclusion
theorem solve92 : AffineWireTree.Solves t92 goal := AffineWireTree.combine t92 l92 goal solve93 solve94
theorem solve95 : AffineWireTree.Solves t95 goal := N95.conclusion
theorem solve91 : AffineWireTree.Solves t91 goal := AffineWireTree.combine t91 l91 goal solve92 solve95
theorem solve87 : AffineWireTree.Solves t87 goal := AffineWireTree.combine t87 l87 goal solve88 solve91
theorem solve83 : AffineWireTree.Solves t83 goal := AffineWireTree.combine t83 l83 goal solve84 solve87
theorem solve100 : AffineWireTree.Solves t100 goal := N100.conclusion
theorem solve103 : AffineWireTree.Solves t103 goal := N103.conclusion
theorem solve105 : AffineWireTree.Solves t105 goal := N105.conclusion
theorem solve106 : AffineWireTree.Solves t106 goal := N106.conclusion
theorem solve104 : AffineWireTree.Solves t104 goal := AffineWireTree.combine t104 l104 goal solve105 solve106
theorem solve102 : AffineWireTree.Solves t102 goal := AffineWireTree.combine t102 l102 goal solve103 solve104
theorem solve107 : AffineWireTree.Solves t107 goal := N107.conclusion
theorem solve101 : AffineWireTree.Solves t101 goal := AffineWireTree.combine t101 l101 goal solve102 solve107
theorem solve99 : AffineWireTree.Solves t99 goal := AffineWireTree.combine t99 l99 goal solve100 solve101
theorem solve108 : AffineWireTree.Solves t108 goal := N108.conclusion
theorem solve98 : AffineWireTree.Solves t98 goal := AffineWireTree.combine t98 l98 goal solve99 solve108
theorem solve112 : AffineWireTree.Solves t112 goal := N112.conclusion
theorem solve113 : AffineWireTree.Solves t113 goal := N113.conclusion
theorem solve111 : AffineWireTree.Solves t111 goal := AffineWireTree.combine t111 l111 goal solve112 solve113
theorem solve114 : AffineWireTree.Solves t114 goal := N114.conclusion
theorem solve110 : AffineWireTree.Solves t110 goal := AffineWireTree.combine t110 l110 goal solve111 solve114
theorem solve116 : AffineWireTree.Solves t116 goal := N116.conclusion
theorem solve117 : AffineWireTree.Solves t117 goal := N117.conclusion
theorem solve115 : AffineWireTree.Solves t115 goal := AffineWireTree.combine t115 l115 goal solve116 solve117
theorem solve109 : AffineWireTree.Solves t109 goal := AffineWireTree.combine t109 l109 goal solve110 solve115
theorem solve97 : AffineWireTree.Solves t97 goal := AffineWireTree.combine t97 l97 goal solve98 solve109
theorem solve121 : AffineWireTree.Solves t121 goal := N121.conclusion
theorem solve122 : AffineWireTree.Solves t122 goal := N122.conclusion
theorem solve120 : AffineWireTree.Solves t120 goal := AffineWireTree.combine t120 l120 goal solve121 solve122
theorem solve123 : AffineWireTree.Solves t123 goal := N123.conclusion
theorem solve119 : AffineWireTree.Solves t119 goal := AffineWireTree.combine t119 l119 goal solve120 solve123
theorem solve125 : AffineWireTree.Solves t125 goal := N125.conclusion
theorem solve129 : AffineWireTree.Solves t129 goal := N129.conclusion
theorem solve130 : AffineWireTree.Solves t130 goal := N130.conclusion
theorem solve128 : AffineWireTree.Solves t128 goal := AffineWireTree.combine t128 l128 goal solve129 solve130
theorem solve131 : AffineWireTree.Solves t131 goal := N131.conclusion
theorem solve127 : AffineWireTree.Solves t127 goal := AffineWireTree.combine t127 l127 goal solve128 solve131
theorem solve134 : AffineWireTree.Solves t134 goal := N134.conclusion
theorem solve135 : AffineWireTree.Solves t135 goal := N135.conclusion
theorem solve133 : AffineWireTree.Solves t133 goal := AffineWireTree.combine t133 l133 goal solve134 solve135
theorem solve136 : AffineWireTree.Solves t136 goal := N136.conclusion
theorem solve132 : AffineWireTree.Solves t132 goal := AffineWireTree.combine t132 l132 goal solve133 solve136
theorem solve126 : AffineWireTree.Solves t126 goal := AffineWireTree.combine t126 l126 goal solve127 solve132
theorem solve124 : AffineWireTree.Solves t124 goal := AffineWireTree.combine t124 l124 goal solve125 solve126
theorem solve118 : AffineWireTree.Solves t118 goal := AffineWireTree.combine t118 l118 goal solve119 solve124
theorem solve96 : AffineWireTree.Solves t96 goal := AffineWireTree.combine t96 l96 goal solve97 solve118
theorem solve82 : AffineWireTree.Solves t82 goal := AffineWireTree.combine t82 l82 goal solve83 solve96
theorem solve0 : AffineWireTree.Solves t0 goal := AffineWireTree.combine t0 l0 goal solve1 solve82
theorem solved : ChildRouter.SolvesCell 9 := CanonicalCaseTable.transfer 9 true solve0
end W113Vega13.C09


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

private theorem solve (c : Fin 32) (hc : flag c 1 = true ∧ flag c 2 = false ∧ flag c 0 = false ∧ flag c 3 = false ∧ flag c 4 = true) : SolvesCell c := by
  fin_cases c
  · exact False.elim ((by decide : ¬ (flag (0 : Fin 32) 1 = true ∧ flag (0 : Fin 32) 2 = false ∧ flag (0 : Fin 32) 0 = false ∧ flag (0 : Fin 32) 3 = false ∧ flag (0 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (1 : Fin 32) 1 = true ∧ flag (1 : Fin 32) 2 = false ∧ flag (1 : Fin 32) 0 = false ∧ flag (1 : Fin 32) 3 = false ∧ flag (1 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (2 : Fin 32) 1 = true ∧ flag (2 : Fin 32) 2 = false ∧ flag (2 : Fin 32) 0 = false ∧ flag (2 : Fin 32) 3 = false ∧ flag (2 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (3 : Fin 32) 1 = true ∧ flag (3 : Fin 32) 2 = false ∧ flag (3 : Fin 32) 0 = false ∧ flag (3 : Fin 32) 3 = false ∧ flag (3 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (4 : Fin 32) 1 = true ∧ flag (4 : Fin 32) 2 = false ∧ flag (4 : Fin 32) 0 = false ∧ flag (4 : Fin 32) 3 = false ∧ flag (4 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (5 : Fin 32) 1 = true ∧ flag (5 : Fin 32) 2 = false ∧ flag (5 : Fin 32) 0 = false ∧ flag (5 : Fin 32) 3 = false ∧ flag (5 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (6 : Fin 32) 1 = true ∧ flag (6 : Fin 32) 2 = false ∧ flag (6 : Fin 32) 0 = false ∧ flag (6 : Fin 32) 3 = false ∧ flag (6 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (7 : Fin 32) 1 = true ∧ flag (7 : Fin 32) 2 = false ∧ flag (7 : Fin 32) 0 = false ∧ flag (7 : Fin 32) 3 = false ∧ flag (7 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (8 : Fin 32) 1 = true ∧ flag (8 : Fin 32) 2 = false ∧ flag (8 : Fin 32) 0 = false ∧ flag (8 : Fin 32) 3 = false ∧ flag (8 : Fin 32) 4 = true)) hc)
  · exact C09.solved
  · exact False.elim ((by decide : ¬ (flag (10 : Fin 32) 1 = true ∧ flag (10 : Fin 32) 2 = false ∧ flag (10 : Fin 32) 0 = false ∧ flag (10 : Fin 32) 3 = false ∧ flag (10 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (11 : Fin 32) 1 = true ∧ flag (11 : Fin 32) 2 = false ∧ flag (11 : Fin 32) 0 = false ∧ flag (11 : Fin 32) 3 = false ∧ flag (11 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (12 : Fin 32) 1 = true ∧ flag (12 : Fin 32) 2 = false ∧ flag (12 : Fin 32) 0 = false ∧ flag (12 : Fin 32) 3 = false ∧ flag (12 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (13 : Fin 32) 1 = true ∧ flag (13 : Fin 32) 2 = false ∧ flag (13 : Fin 32) 0 = false ∧ flag (13 : Fin 32) 3 = false ∧ flag (13 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (14 : Fin 32) 1 = true ∧ flag (14 : Fin 32) 2 = false ∧ flag (14 : Fin 32) 0 = false ∧ flag (14 : Fin 32) 3 = false ∧ flag (14 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (15 : Fin 32) 1 = true ∧ flag (15 : Fin 32) 2 = false ∧ flag (15 : Fin 32) 0 = false ∧ flag (15 : Fin 32) 3 = false ∧ flag (15 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (16 : Fin 32) 1 = true ∧ flag (16 : Fin 32) 2 = false ∧ flag (16 : Fin 32) 0 = false ∧ flag (16 : Fin 32) 3 = false ∧ flag (16 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (17 : Fin 32) 1 = true ∧ flag (17 : Fin 32) 2 = false ∧ flag (17 : Fin 32) 0 = false ∧ flag (17 : Fin 32) 3 = false ∧ flag (17 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (18 : Fin 32) 1 = true ∧ flag (18 : Fin 32) 2 = false ∧ flag (18 : Fin 32) 0 = false ∧ flag (18 : Fin 32) 3 = false ∧ flag (18 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (19 : Fin 32) 1 = true ∧ flag (19 : Fin 32) 2 = false ∧ flag (19 : Fin 32) 0 = false ∧ flag (19 : Fin 32) 3 = false ∧ flag (19 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (20 : Fin 32) 1 = true ∧ flag (20 : Fin 32) 2 = false ∧ flag (20 : Fin 32) 0 = false ∧ flag (20 : Fin 32) 3 = false ∧ flag (20 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (21 : Fin 32) 1 = true ∧ flag (21 : Fin 32) 2 = false ∧ flag (21 : Fin 32) 0 = false ∧ flag (21 : Fin 32) 3 = false ∧ flag (21 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (22 : Fin 32) 1 = true ∧ flag (22 : Fin 32) 2 = false ∧ flag (22 : Fin 32) 0 = false ∧ flag (22 : Fin 32) 3 = false ∧ flag (22 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (23 : Fin 32) 1 = true ∧ flag (23 : Fin 32) 2 = false ∧ flag (23 : Fin 32) 0 = false ∧ flag (23 : Fin 32) 3 = false ∧ flag (23 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (24 : Fin 32) 1 = true ∧ flag (24 : Fin 32) 2 = false ∧ flag (24 : Fin 32) 0 = false ∧ flag (24 : Fin 32) 3 = false ∧ flag (24 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (25 : Fin 32) 1 = true ∧ flag (25 : Fin 32) 2 = false ∧ flag (25 : Fin 32) 0 = false ∧ flag (25 : Fin 32) 3 = false ∧ flag (25 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (26 : Fin 32) 1 = true ∧ flag (26 : Fin 32) 2 = false ∧ flag (26 : Fin 32) 0 = false ∧ flag (26 : Fin 32) 3 = false ∧ flag (26 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (27 : Fin 32) 1 = true ∧ flag (27 : Fin 32) 2 = false ∧ flag (27 : Fin 32) 0 = false ∧ flag (27 : Fin 32) 3 = false ∧ flag (27 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (28 : Fin 32) 1 = true ∧ flag (28 : Fin 32) 2 = false ∧ flag (28 : Fin 32) 0 = false ∧ flag (28 : Fin 32) 3 = false ∧ flag (28 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (29 : Fin 32) 1 = true ∧ flag (29 : Fin 32) 2 = false ∧ flag (29 : Fin 32) 0 = false ∧ flag (29 : Fin 32) 3 = false ∧ flag (29 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (30 : Fin 32) 1 = true ∧ flag (30 : Fin 32) 2 = false ∧ flag (30 : Fin 32) 0 = false ∧ flag (30 : Fin 32) 3 = false ∧ flag (30 : Fin 32) 4 = true)) hc)
  · exact False.elim ((by decide : ¬ (flag (31 : Fin 32) 1 = true ∧ flag (31 : Fin 32) 2 = false ∧ flag (31 : Fin 32) 0 = false ∧ flag (31 : Fin 32) 3 = false ∧ flag (31 : Fin 32) 4 = true)) hc)

theorem group : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro w h1 h2 h0 h3 h4 hn hm hp h10 h30 h43 hP hQ hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hQ
  have hw : Admissible w := ⟨hn, hm, hp, h10, h30, h43, hP, hQ', hI⟩
  have hs : SparseHalf w := by
    apply route (P := fun c => flag c 1 = true ∧ flag c 2 = false ∧ flag c 0 = false ∧ flag c 3 = false ∧ flag c 4 = true) solve w hw
    refine ⟨?_ , ?_ , ?_ , ?_ , ?_ ⟩
    · rw [reconstruct]
      simp only [chosen, pair1, decide_eq_true h1]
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

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1.H3 := W113Vega13.ReleaseChild.group
