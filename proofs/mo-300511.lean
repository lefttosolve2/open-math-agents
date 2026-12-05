import OMAStatements.S_mo_300511
import Mathlib

open Finset OMA.S_mo_300511

namespace OMAaux

noncomputable def chi (d : ℕ) (x : ℝ) : ℝ := ∑ c ∈ range (d+1), x ^ c * (x⁻¹) ^ (d - c)

lemma child_anti {n : ℕ} (p : Fin (n+1) → ℕ) (hp : Antitone p) (c : Extensions p) :
    Antitone (child p c) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have h1 : p j.succ ≤ p j.castSucc := hp (Fin.le_def.mpr (by simp))
    have h2 : p j.castSucc ≤ p i.succ := hp (Fin.le_def.mpr (by
      have := Fin.lt_def.mp hlt
      simp only [Fin.val_succ, Fin.val_castSucc]; omega))
    have h3 := (c j).isLt
    unfold child; omega

lemma child_zero_le {n : ℕ} (p : Fin (n+2) → ℕ) (hp : Antitone p) (c : Extensions p) :
    child p c 0 ≤ p 0 := by
  have h1 : p (Fin.succ 0) ≤ p (Fin.castSucc 0) := hp (by simp)
  have h3 := (c 0).isLt
  have h4 : p (Fin.castSucc 0) = p 0 := rfl
  unfold child
  omega

lemma step (x : ℝ) (r : ℕ) (p : Fin (r+1+2) → ℕ) :
    tableauSchur (r+1+2) (letters x x⁻¹ (r+1)) p =
      ∑ c : Extensions p, tableauSchur (r+2) (letters x x⁻¹ r) (child p c) := by
  simp [tableauSchur, letters]

lemma base (x : ℝ) (hx : x ≠ 0) (p : Fin 2 → ℕ) (hp : p 1 ≤ p 0) :
    tableauSchur 2 (letters x x⁻¹ 0) p = chi (p 0 - p 1) x := by
  simp only [tableauSchur, letters, chi]
  simp [child]
  have e := Equiv.sum_comp (Equiv.piUnique (fun i : Fin 1 => Fin (p i.castSucc - p i.succ + 1)))
    (fun k => x ^ (p 1 + (k:ℕ)) * (x ^ (p 0 + p 1 - (p 1 + (k:ℕ))))⁻¹)
  have e2 := Fin.sum_univ_eq_sum_range
    (fun k => x ^ (p 1 + k) * (x ^ (p 0 + p 1 - (p 1 + k)))⁻¹) (p 0 - p 1 + 1)
  refine (e.trans e2).trans (Finset.sum_congr rfl (fun k hk => ?_))
  have hk' := Finset.mem_range.mp hk
  have e3 : p 0 + p 1 - (p 1 + k) = (p 0 - p 1 - k) + p 1 := by omega
  have h1 : x ^ p 1 ≠ 0 := pow_ne_zero _ hx
  have h2 : x ^ (p 0 - p 1 - k) ≠ 0 := pow_ne_zero _ hx
  rw [e3, pow_add, pow_add]
  field_simp

lemma euler_laurent {ι : Type*} (s : Finset ι) (a : ι → ℝ) (k : ι → ℤ) (x : ℝ) (hx : x ≠ 0) :
    euler (fun y => ∑ i ∈ s, a i * y ^ (k i)) x = ∑ i ∈ s, (a i * k i) * x ^ (k i) := by
  have h : HasDerivAt (fun y : ℝ => ∑ i ∈ s, a i * y ^ (k i))
      (∑ i ∈ s, a i * (k i * x ^ (k i - 1))) x :=
    HasDerivAt.fun_sum (fun i _ => (hasDerivAt_zpow (k i) x (Or.inl hx)).const_mul (a i))
  unfold euler
  rw [h.deriv, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [zpow_sub_one₀ hx]
  have : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
  linear_combination (a i * k i * x ^ k i) * this

lemma euler_congr {f g : ℝ → ℝ} (h : ∀ y, y ≠ 0 → f y = g y) (x : ℝ) (hx : x ≠ 0) :
    euler f x = euler g x := by
  unfold euler
  congr 1
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy using h y hy

lemma sumsq_aux (t : ℝ) (n : ℕ) : ∑ c ∈ range n, (2 * (c:ℝ) - t)^2 =
    (2/3) * n * (n-1) * (2*n-1) - 2 * t * n * (n-1) + n * t^2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sumsq (d : ℕ) : ∑ c ∈ range (d+1), (2 * (c:ℝ) - d)^2 = 2 * ((d+2).choose 3 : ℝ) := by
  rw [sumsq_aux]
  have h1' : (d+2) * (d+1).choose 2 = (d+2).choose 3 * 3 := Nat.add_one_mul_choose_eq (d+1) 2
  have h2' : (d+1) * d = (d+1).choose 2 * 2 := by
    have := Nat.add_one_mul_choose_eq d 1
    rwa [Nat.choose_one_right] at this
  have h1 : ((d:ℝ)+2) * ((d+1).choose 2 : ℝ) = ((d+2).choose 3 : ℝ) * 3 := by exact_mod_cast h1'
  have h2 : ((d:ℝ)+1) * (d:ℝ) = ((d+1).choose 2 : ℝ) * 2 := by exact_mod_cast h2'
  push_cast
  linear_combination (2/3 : ℝ) * h1 + (((d:ℝ)+2)/3) * h2

lemma closed (x : ℝ) (hx : x ≠ 0) : ∀ (r : ℕ) (p : Fin (r+2) → ℕ), Antitone p → ∀ N, p 0 ≤ N →
    tableauSchur (r+2) (letters x x⁻¹ r) p =
      ∑ d ∈ range (N+1), (multiplicity d r p : ℝ) * chi d x := by
  intro r
  induction r with
  | zero =>
    intro p hp N hN
    have h10 : p 1 ≤ p 0 := hp (by decide)
    rw [base x hx p h10, Finset.sum_eq_single (p 0 - p 1)]
    · simp [OMA.S_mo_300511.multiplicity]
    · intro d _ hd
      simp [OMA.S_mo_300511.multiplicity, Ne.symm hd]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  | succ r ih =>
    intro p hp N hN
    rw [step, Finset.sum_congr rfl (fun c _ => ih (child p c) (child_anti p hp c) N
      ((child_zero_le p hp c).trans hN)), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [← Finset.sum_mul]
    congr 1
    simp [OMA.S_mo_300511.multiplicity]

def ex (i : (_ : ℕ) × ℕ) : ℤ := 2 * (i.2 : ℤ) - i.1

def idx (N : ℕ) : Finset ((_ : ℕ) × ℕ) := (range (N+1)).sigma (fun d => range (d+1))

lemma laurent_form (m : ℕ → ℝ) (N : ℕ) (y : ℝ) (hy : y ≠ 0) :
    ∑ d ∈ range (N+1), m d * chi d y = ∑ i ∈ idx N, m i.1 * y ^ ex i := by
  unfold idx
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  unfold chi
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun c hc => ?_)
  have hc' : c ≤ d := by have := Finset.mem_range.mp hc; omega
  congr 1
  show y ^ c * (y⁻¹) ^ (d - c) = y ^ (2 * (c:ℤ) - d)
  rw [show 2 * (c:ℤ) - d = (c : ℤ) - ((d - c : ℕ) : ℤ) by push_cast [Nat.cast_sub hc']; ring,
    zpow_sub₀ hy, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]

lemma final_sum (m : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ idx N, m i.1 * (ex i : ℝ) * (ex i : ℝ) = ∑ d ∈ range (N+1), m d * (2 * ((d+2).choose 3 : ℝ)) := by
  unfold idx
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [← sumsq d, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  simp only [ex]
  push_cast
  ring

end OMAaux

open OMAaux

theorem OMA.solution : type_of% @OMA.S_mo_300511.main := by
  intro r p hp
  have hF : ∀ y : ℝ, y ≠ 0 → tableauSchur (r+2) (letters y y⁻¹ r) p =
      ∑ i ∈ idx (p 0), (multiplicity i.1 r p : ℝ) * y ^ ex i := fun y hy => by
    rw [closed y hy r p hp (p 0) le_rfl]
    exact laurent_form (fun d => (multiplicity d r p : ℝ)) (p 0) y hy
  have hE : ∀ y : ℝ, y ≠ 0 → euler (fun x : ℝ => tableauSchur (r+2) (letters x x⁻¹ r) p) y =
      ∑ i ∈ idx (p 0), ((multiplicity i.1 r p : ℝ) * ex i) * y ^ ex i := fun y hy => by
    rw [euler_congr hF y hy]
    exact euler_laurent (idx (p 0)) (fun i => (multiplicity i.1 r p : ℝ)) ex y hy
  rw [euler_congr hE 1 one_ne_zero,
    euler_laurent (idx (p 0)) (fun i => (multiplicity i.1 r p : ℝ) * ex i) ex 1 one_ne_zero]
  simp only [one_zpow, mul_one]
  rw [final_sum (fun d => (multiplicity d r p : ℝ)) (p 0), Finset.sum_div]
  push_cast
  refine Finset.sum_congr rfl (fun d _ => ?_)
  ring

