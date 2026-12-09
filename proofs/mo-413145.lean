import OMAStatements.S_mo_413145
import Mathlib

-- Problem: mo-413145
-- Upstream: https://mathoverflow.net/questions/413145
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux413145
open OMA.S_mo_413145

noncomputable def F (δ ε : ℝ) (m : ℕ) (b : Bool) (f : Fin m → Bool) : ℝ :=
  if |(pathSum m b f : ℝ) / ((m : ℝ) + 1)| ≤ 1 - ε then
      (1 / 2) * ∏ i, (if f i then δ else 1 - δ)
    else 0

def single (m : ℕ) (k : Fin m) : Fin m → Bool := fun i => decide (i = k)

lemma tailProb_eq (δ ε : ℝ) (m : ℕ) : tailProb δ ε m = ∑ b, ∑ f, F δ ε m b f := rfl

lemma pathSum_false (m : ℕ) (b : Bool) :
    pathSum m b (fun _ => false) = (if b then 1 else -1) * ((m : ℤ) + 1) := by
  simp [pathSum]

lemma sum_range_aux (k : ℕ) : ∀ n, ∑ j ∈ Finset.range n, (if k < j then (-1 : ℤ) else 1) =
    if n ≤ k + 1 then (n : ℤ) else 2 * k + 2 - n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; split_ifs <;> omega

lemma pathSum_single (m : ℕ) (b : Bool) (k : Fin m) :
    pathSum m b (single m k) = (if b then 1 else -1) * (2 * (k : ℤ) + 1 - m) := by
  unfold pathSum single
  rw [← Finset.mul_sum]
  congr 1
  have h : ∀ j : Fin (m + 1), ∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val < j.val),
      (if decide (i = k) = true then (-1 : ℤ) else 1) = if k.val < j.val then -1 else 1 := by
    intro j
    simp only [decide_eq_true_eq]
    rw [Finset.prod_ite_eq']
    simp
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun j => if k.val < j then (-1 : ℤ) else 1) (m + 1),
    sum_range_aux]
  have := k.isLt
  split_ifs <;> omega

lemma weight_single (δ : ℝ) (m : ℕ) (k : Fin m) :
    ∏ i, (if single m k i then δ else 1 - δ) = δ * (1 - δ) ^ (m - 1) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  simp only [single, decide_true, if_true]
  rw [Finset.prod_congr rfl (g := fun _ => 1 - δ) (by
    intro i hi; simp [Finset.ne_of_mem_erase hi])]
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]

lemma w_nonneg (δ : ℝ) (m : ℕ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (f : Fin m → Bool) :
    0 ≤ ∏ i, (if f i then δ else 1 - δ) :=
  Finset.prod_nonneg (fun i _ => by split_ifs <;> linarith)

lemma w_sum (δ : ℝ) (m : ℕ) : ∑ f : Fin m → Bool, ∏ i, (if f i then δ else 1 - δ) = 1 := by
  have := Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => if b then δ else 1 - δ)
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, add_sub_cancel,
    Finset.prod_const_one] at this
  rw [← this]

lemma F_nonneg (δ ε : ℝ) (m : ℕ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (b : Bool) (f : Fin m → Bool) :
    0 ≤ F δ ε m b f := by
  unfold F
  split_ifs
  · exact mul_nonneg (by norm_num) (w_nonneg δ m h0 h1 f)
  · exact le_refl _

end OMA.Aux413145

open OMA.Aux413145 in
theorem OMA.solution : type_of% @OMA.S_mo_413145.main := by
  intro δ ε m hδ0 hδ1 hε0 hε1 hm
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  constructor
  · have hterm : ∀ b f, F δ ε m b f ≤ (1 / 2) * ∏ i, (if f i then δ else 1 - δ) -
        (1 / 2) * (if f = (fun _ => false) then ∏ i, (if f i then δ else 1 - δ) else 0) := by
      intro b f
      by_cases hf : f = fun _ => false
      · subst hf
        rw [if_pos rfl]
        unfold F
        rw [if_neg]
        · simp
        · have : |((OMA.S_mo_413145.pathSum m b fun _ => false : ℤ) : ℝ) / ((m : ℝ) + 1)| = 1 := by
            rw [OMA.Aux413145.pathSum_false]
            push_cast
            rw [abs_div, abs_mul, abs_of_pos hm1]
            cases b <;> simp [hm1.ne']
          rw [this]; linarith
      · rw [if_neg hf]
        unfold F
        split_ifs
        · linarith
        · have := w_nonneg δ m hδ0.le hδ1.le f
          linarith
    rw [tailProb_eq]
    calc _ ≤ ∑ b : Bool, ∑ f : Fin m → Bool, ((1 / 2) * ∏ i, (if f i then δ else 1 - δ) -
          (1 / 2) * (if f = (fun _ => false) then ∏ i, (if f i then δ else 1 - δ) else 0)) :=
          Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun f _ => hterm b f
      _ = 1 - (1 - δ) ^ m := by
          simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, w_sum, Finset.sum_ite_eq',
            Finset.mem_univ, if_true, Fintype.sum_bool]
          simp
          ring
      _ ≤ m * δ := by
          have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -δ by linarith) m
          have e : (1 : ℝ) + -δ = 1 - δ := by ring
          rw [e] at this
          linarith
  · set c : ℝ := (1 - ε) * ((m : ℝ) + 1) with hc
    set w1 : ℝ := δ * (1 - δ) ^ (m - 1) with hw1
    have hw1n : 0 ≤ w1 := mul_nonneg hδ0.le (pow_nonneg (by linarith) _)
    have hc0 : 0 ≤ c := mul_nonneg (by linarith) hm1.le
    have hcm : c < (m : ℝ) + 1 := by rw [hc]; nlinarith
    have hsingle : ∀ (b : Bool) (k : Fin m), F δ ε m b (single m k) =
        if |(2 * (k.val : ℝ) + 1 - m)| ≤ c then (1 / 2) * w1 else 0 := by
      intro b k
      unfold F
      rw [weight_single, pathSum_single]
      have key : |(((if b then 1 else -1) * (2 * (k : ℤ) + 1 - m) : ℤ) : ℝ) / ((m : ℝ) + 1)|
          ≤ 1 - ε ↔ |(2 * (k.val : ℝ) + 1 - m)| ≤ c := by
        push_cast
        rw [abs_div, abs_mul, abs_of_pos hm1, div_le_iff₀ hm1]
        cases b <;> simp [hc]
      by_cases h : |(2 * (k.val : ℝ) + 1 - m)| ≤ c
      · rw [if_pos (key.mpr h), if_pos h]
      · rw [if_neg (mt key.mp h), if_neg h]
    have hinj : Function.Injective (single m) := by
      intro k1 k2 h
      have := congrFun h k1
      simp only [single, decide_true] at this
      exact of_decide_eq_true this.symm
    have hlow1 : ∀ b, ∑ k : Fin m, F δ ε m b (single m k) ≤ ∑ f, F δ ε m b f := by
      intro b
      calc ∑ k : Fin m, F δ ε m b (single m k)
          = ∑ f ∈ Finset.univ.image (single m), F δ ε m b f :=
            (Finset.sum_image (fun x _ y _ hxy => hinj hxy)).symm
        _ ≤ ∑ f, F δ ε m b f :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun f _ _ => F_nonneg δ ε m hδ0.le hδ1.le b f)
    set N : ℕ := ⌊c⌋₊ with hN
    have hNc : (N : ℝ) ≤ c := Nat.floor_le hc0
    have hcN : c < N + 1 := Nat.lt_floor_add_one c
    have hNm : N ≤ m := by
      have : N < m + 1 := (Nat.floor_lt hc0).mpr (by exact_mod_cast hcm)
      omega
    set a : ℕ := (m - N) / 2 with ha
    have ha1 : m ≤ 2 * a + N + 1 := by omega
    have ha2 : 2 * a + N ≤ m + 1 := by omega
    have ha3 : a + N ≤ m := by omega
    have hcount : (N : ℝ) * w1 ≤ ∑ k : Fin m, if |(2 * (k.val : ℝ) + 1 - m)| ≤ c then w1 else 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => if |(2 * (k : ℝ) + 1 - m)| ≤ c then w1 else 0) m]
      calc (N : ℝ) * w1 = ∑ k ∈ Finset.Ico a (a + N), w1 := by simp
        _ = ∑ k ∈ Finset.Ico a (a + N), if |(2 * (k : ℝ) + 1 - m)| ≤ c then w1 else 0 := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [Finset.mem_Ico] at hk
            rw [if_pos]
            have r1 : (m : ℝ) ≤ 2 * a + N + 1 := by exact_mod_cast ha1
            have r2 : (2 * a : ℝ) + N ≤ m + 1 := by exact_mod_cast ha2
            have r3 : (a : ℝ) ≤ k := by exact_mod_cast hk.1
            have r4 : (k : ℝ) + 1 ≤ a + N := by exact_mod_cast hk.2
            rw [abs_le]; constructor <;> linarith
        _ ≤ ∑ k ∈ Finset.range m, if |(2 * (k : ℝ) + 1 - m)| ≤ c then w1 else 0 := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro k hk
              rw [Finset.mem_Ico] at hk
              rw [Finset.mem_range]; omega
            · intro k _ _; split_ifs <;> linarith
    rw [tailProb_eq]
    calc ((1 - ε) * ((m : ℝ) + 1) - 1) * δ * (1 - δ) ^ (m - 1) = (c - 1) * w1 := by ring
      _ ≤ (N : ℝ) * w1 := mul_le_mul_of_nonneg_right (by linarith) hw1n
      _ ≤ ∑ k : Fin m, if |(2 * (k.val : ℝ) + 1 - m)| ≤ c then w1 else 0 := hcount
      _ = ∑ k : Fin m, ∑ b : Bool, F δ ε m b (single m k) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Fintype.sum_bool, hsingle, hsingle]
          split_ifs <;> ring
      _ = ∑ b : Bool, ∑ k : Fin m, F δ ε m b (single m k) := Finset.sum_comm
      _ ≤ ∑ b : Bool, ∑ f, F δ ε m b f := Finset.sum_le_sum fun b _ => hlow1 b
