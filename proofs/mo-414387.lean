import OMAStatements.S_mo_414387
import Mathlib
open Filter Topology Finset OMA.S_mo_414387
private noncomputable def ang (k j : ℕ) : ℝ := 2 * Real.pi * (j+1) / (2*k+1)
private lemma roots (k m : ℕ) (hm : 0 < m) (hk : m ≤ k) : 1 + 2 * ∑ j ∈ range k, Real.cos (ang k j * m) = 0 := by
  let x := Real.pi * m / (2*k+1)
  have hd : (0:ℝ) < 2*k+1 := by positivity
  have hmx : (m:ℝ) < 2*k+1 := by exact_mod_cast (show m < 2*k+1 by omega)
  have hx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi (by dsimp [x]; positivity) (by dsimp [x]; apply (div_lt_iff₀ hd).2; nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hmx)])
  let f := fun j : ℕ => Real.sin ((2*j+1)*x)
  have ht (j : ℕ) : 2 * Real.sin x * Real.cos (ang k j * m) = f (j+1) - f j := by
    have ha : ang k j * m = (2*(j:ℝ)+2)*x := by unfold ang x; ring
    rw [ha]; dsimp [f]; push_cast
    rw [show (2*((j:ℝ)+1)+1)*x = (2*j+2)*x+x by ring, show (2*(j:ℝ)+1)*x = (2*j+2)*x-x by ring, Real.sin_add, Real.sin_sub]; ring
  have hf : f k = 0 := by
    dsimp [f, x]
    have hdk : (2 * (k:ℝ) + 1) * (Real.pi * (m:ℝ) / (2 * (k:ℝ) + 1)) = (m:ℝ) * Real.pi := by field_simp
    rw [hdk, Real.sin_nat_mul_pi]
  have hh := sum_range_sub f k
  rw [← sum_congr rfl (fun i _ => ht i), ← mul_sum, hf] at hh
  simp [f] at hh
  apply (mul_left_cancel₀ hx.ne' : ∀ {a b : ℝ}, Real.sin x * a = Real.sin x * b → a = b)
  nlinarith
private lemma splitSum (k : ℕ) (a : ℕ → ℝ) (b : ℝ) : (∑ j ∈ range (2*k), if j < k then a j else b) = (∑ j ∈ range k, a j) + k*b := by
  rw [two_mul, sum_range_add]; congr 1
  · apply sum_congr rfl; intro i hi; simp [mem_range.mp hi]
  · simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414387.main) := by
  intro h
  let t := fun k : ℕ => Real.exp (-(k:ℝ)) / (k+1)
  let c := fun k j : ℕ => if j < k then t k else (k:ℝ)+1
  let g := fun k j : ℕ => if j < k then ang k j else 2*Real.pi
  have hh := h c g (by
    intro k j hj
    dsimp [c, g]
    split_ifs with h₁
    · constructor
      · dsimp [t]; positivity
      · dsimp [ang]; positivity
    · constructor <;> positivity) (by
    refine ⟨3, by norm_num, ?_⟩
    intro k m hm hk
    have hk' : m ≤ k := by omega
    have H := roots k m hm hk'
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    have hkR : (m:ℝ) ≤ k := by exact_mod_cast hk'
    have hcos : Real.cos (2*Real.pi*m) = 1 := by rw [show 2*Real.pi*(m:ℝ) = m*(2*Real.pi) by ring, Real.cos_nat_mul_two_pi]
    have form : moment k m c g = 1 - Real.exp (-t k*m) + 2*k*Real.exp (-((k:ℝ)+1)*m) := by
      have heq (j : ℕ) : Real.exp (-c k j * m) * Real.cos (g k j * m) = (if j < k then Real.exp (-t k*m) * Real.cos (ang k j*m) else Real.exp (-((k:ℝ)+1)*m)) := by
        by_cases q : j < k <;> simp [c,g,q,hcos]
      unfold moment
      simp_rw [heq]
      rw [splitSum, ← mul_sum]
      have hh' := congrArg (fun a : ℝ => a * Real.exp (-t k*m)) H
      linarith [hh']
    have hpos : 0 ≤ t k * m := by dsimp [t]; positivity
    have h1 : t k * m ≤ Real.exp (-(m:ℝ)) := calc
      _ ≤ t k * (k+1) := mul_le_mul_of_nonneg_left (by linarith) (by dsimp [t]; positivity)
      _ = _ := by dsimp [t]; field_simp
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    have h2 : (k:ℝ) * Real.exp (-((k:ℝ)+1)*m) ≤ Real.exp (-(m:ℝ)) := by
      rw [show -((k:ℝ)+1)*m = -(m:ℝ) + -(k*m:ℝ) by ring, Real.exp_add, Real.exp_neg (k*m:ℝ)]
      have hh' : (k:ℝ) ≤ Real.exp (k*m) := by nlinarith [Real.add_one_le_exp (k*m), mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr hm')]
      calc _ = ((k:ℝ) / Real.exp (k*m)) * Real.exp (-m) := by ring
           _ ≤ 1 * _ := mul_le_mul_of_nonneg_right ((div_le_one (Real.exp_pos _)).2 hh') (Real.exp_pos _).le
           _ = _ := one_mul _
    rw [form, abs_of_nonneg (by have he : Real.exp (-t k*m) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith); positivity <;> nlinarith [Real.exp_pos (-((k:ℝ)+1)*m), mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Real.exp_pos (-((k:ℝ)+1)*m)).le])]; nlinarith [Real.add_one_le_exp (-t k*m)])
  have ev := hh.eventually_lt_const (show (0:ℝ) < 1/4 by norm_num)
  obtain ⟨k,hk,he⟩ := (ev.and (eventually_ge_atTop 1)).exists
  dsimp [g] at hk
  simp_rw [apply_ite Real.cos, Real.cos_two_pi] at hk
  rw [splitSum,mul_one] at hk
  have H := roots k 1 (by decide) he
  simp only [Nat.cast_one,mul_one] at H
  have hd : (0:ℝ) < 4*k+1 := by positivity
  have hh' := (div_lt_iff₀ hd).mp hk
  have : (1:ℝ) ≤ k := by exact_mod_cast he
  linarith
