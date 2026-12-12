import OMAStatements.S_mo_304136
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_mo_304136 Filter Topology
namespace Wells
noncomputable section
variable {n : ℕ} {c a : Vec n}

def line (x v : Vec n) (t : ℝ) : Vec n := fun i => x i + t * v i
def e (j : Fin n) : Vec n := fun i => if i = j then 1 else 0
def dc (a x v : Vec n) := ∑ i, a i * (4 * x i * (x i ^ 2 - 1) * v i)

lemma dcost (a x v : Vec n) :
    HasDerivAt (fun t => cost a (line x v t)) (dc a x v) 0 := by
  unfold cost dc
  apply HasDerivAt.fun_sum
  intro i _
  have d := (((((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (x i)).fun_pow 2).sub_const 1).fun_pow 2
  have h := d.const_mul (a i)
  convert h using 1 <;> first | rfl | (norm_num only [Nat.cast_ofNat, zero_mul, add_zero, pow_one, one_mul, Nat.reduceSub]; ring)

lemma line0 (x v : Vec n) : line x v 0 = x := by ext; simp [line]

lemma slope (c a x v : Vec n) :
    HasDerivAt (fun t => energy c a (line x v t))
      (dc c x v + 2 * cost a x * dc a x v) 0 := by
  have s := (dcost c x v).add ((dcost a x v).fun_pow 2)
  simpa [line0, Pi.add_def, energy] using s

lemma pos (ha : ∀ i, 0 ≤ a i) (x : Vec n) : 0 ≤ cost a x :=
  Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (sq_nonneg _)


lemma crit (hc : ∀ i, 0 < c i) (ha : ∀ i, 0 ≤ a i) (x : Vec n) :
    Critical (energy c a) x ↔ ∀ i, x i = 0 ∨ x i ^ 2 = 1 := by
  constructor
  · intro h i
    have q := (slope c a x (e i)).unique (h (e i))
    simp [dc, e, mul_ite] at q
    have p : 0 < c i + 2 * cost a x * a i := add_pos_of_pos_of_nonneg (hc i)
      (mul_nonneg (mul_nonneg (by norm_num) (pos ha x)) (ha i))
    have r : (c i + 2 * cost a x * a i) * (4 * x i * (x i ^ 2 - 1)) = 0 := by
      linear_combination q
    have s := (mul_eq_zero.mp r).resolve_left p.ne'
    simpa [sub_eq_zero] using s
  · intro h v
    have z (b : Vec n) : dc b x v = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rcases h i with h | h <;> simp only [h] <;> ring
    simpa only [z, mul_zero, add_zero] using! slope c a x v

lemma necessary (x : Vec n) (h : IsLocalMin (energy c a) x) :
    Critical (energy c a) x := by
  intro v
  have k : IsLocalMin (energy c a) (line x v 0) := by rw [line0]; exact h
  have t : ContinuousAt (line x v) 0 := by unfold line; fun_prop
  have u := slope c a x v
  have r := (k.comp_continuous t).hasDerivAt_eq_zero u
  rw [r] at u
  exact u

lemma nonzero (hc : ∀ i, 0 < c i) (ha : ∀ i, 0 ≤ a i) (x : Vec n)
    (h : IsLocalMin (energy c a) x) (j : Fin n) : x j ≠ 0 := by
  intro hj
  have k : IsLocalMin (energy c a) (line x (e j) 0) := by rw [line0]; exact h
  have t : ContinuousAt (line x (e j)) 0 := by unfold line; fun_prop
  have r : ∀ᶠ u in 𝓝 (0 : ℝ), energy c a x ≤ energy c a (line x (e j) u) := by
    have p := k.comp_continuous t
    change ∀ᶠ u in 𝓝 (0 : ℝ), energy c a (line x (e j) 0) ≤ _ at p
    rwa [line0] at p
  obtain ⟨u,hu,lo,hi⟩ := (r.filter_mono nhdsWithin_le_nhds |>.and
    (show ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Set.Ioo 0 1 from Ioo_mem_nhdsGT zero_lt_one)).exists
  let y := line x (e j) u
  have less : (y j ^ 2 - 1)^2 < (x j ^ 2 - 1)^2 := by
    norm_num [y, line, hj, e]
    rw [abs_lt]
    constructor <;> nlinarith
  have comp (i : Fin n) : (y i ^ 2 - 1)^2 ≤ (x i ^ 2 - 1)^2 := by
    by_cases h' : i = j
    · exact h'.symm ▸ less.le
    · simp [y, line, e, h']
  have s : cost c y < cost c x := Finset.sum_lt_sum
    (fun i _ => mul_le_mul_of_nonneg_left (comp i) (hc i).le)
    ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left less (hc j)⟩
  have m : cost a y ≤ cost a x := Finset.sum_le_sum
    (fun i _ => mul_le_mul_of_nonneg_left (comp i) (ha i))
  exact (add_lt_add_of_lt_of_le s (pow_le_pow_left₀ (pos ha y) m 2)).not_ge hu


lemma lowest (hc : ∀ i, 0 < c i) (x : Vec n) (hx : ∀ i, x i ^ 2 = 1) (y : Vec n) :
    energy c a x ≤ energy c a y := by
  have z (b : Vec n) : cost b x = 0 := by simp [cost, hx]
  rw [energy, z, z, zero_pow (by decide : 2 ≠ 0), zero_add]
  exact add_nonneg (pos (fun i => (hc i).le) y) (sq_nonneg _)

lemma roots (hc : ∀ i, 0 < c i) (ha : ∀ i, 0 ≤ a i) (x : Vec n) :
    IsLocalMin (energy c a) x ↔ ∀ i, x i ^ 2 = 1 := by
  constructor
  · intro h i
    exact (((crit hc ha x).mp (necessary x h)) i).resolve_left (nonzero hc ha x h i)
  · intro h
    exact Filter.Eventually.of_forall (lowest hc x h)
end
end Wells
open Wells

theorem OMA.solution : type_of% @OMA.S_mo_304136.main := by
  intro n c a hc ha F
  have cset : {x | Critical F x} = Set.pi Set.univ (fun _ : Fin n => ({0,1,-1} : Set ℝ)) := by
    ext x
    simp [F, crit hc ha, Set.pi, sq_eq_one_iff]
  have mset : {x | IsLocalMin F x} = Set.pi Set.univ (fun _ : Fin n => ({1,-1} : Set ℝ)) := by
    ext x
    simp [F, roots hc ha, Set.pi, sq_eq_one_iff]
  have pair := Set.encard_pair (by norm_num : (1 : ℝ) ≠ -1)
  have three : ({0,1,-1} : Set ℝ).encard = 3 := by
    rw [Set.encard_insert_of_notMem (by norm_num), pair]
    norm_num
  refine ⟨?_,?_, fun x h => ⟨necessary x h, lowest hc x ((roots hc ha x).mp h)⟩⟩
  · rw [cset, Set.encard_pi_eq_prod_encard]
    simp [three]
  · rw [mset, Set.encard_pi_eq_prod_encard]
    simp [pair]


