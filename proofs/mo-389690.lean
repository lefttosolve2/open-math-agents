import OMAStatements.S_mo_389690
import Mathlib
open scoped Matrix.Norms.L2Operator
namespace W249

lemma opnorm_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hA : ∀ x : Fin n → ℝ, ∑ i, (Matrix.mulVec A x) i ^ 2 ≤ K ^ 2 * ∑ i, x i ^ 2) : ‖A‖ ≤ K := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hK (fun x => ?_)
  have h1 := hA (WithLp.ofLp x)
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  simpa using h1

lemma sum_le_opnorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    ∑ i, (Matrix.mulVec A v) i ^ 2 ≤ ‖A‖ ^ 2 * ∑ i, v i ^ 2 := by
  have h1 := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 v)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at h2
  simpa using h2


noncomputable def h (t : ℤ) : ℝ := if Odd t then ((t:ℝ))⁻¹ else 0

lemma h_zero : h 0 = 0 := by simp [h]

lemma h_neg (t : ℤ) : h (-t) = - h t := by
  unfold h
  by_cases ht : Odd t
  · have : Odd (-t) := ht.neg
    simp [ht, this, inv_neg]
  · have : ¬ Odd (-t) := by rwa [odd_neg]
    simp [ht, this]

lemma abs_h_le (t : ℤ) : |h t| ≤ |(t:ℝ)|⁻¹ := by
  unfold h; split_ifs <;> simp [abs_inv]

lemma abs_h_le_of (t : ℤ) (D : ℝ) (hD : 0 < D) (ht : D ≤ |(t:ℝ)|) : |h t| ≤ D⁻¹ :=
  (abs_h_le t).trans (inv_anti₀ hD ht)

noncomputable def φ (t : ℤ) : ℝ := 2 / (2 * (t:ℝ) - 1)

lemma one_le_abs_two_mul_sub (t : ℤ) : 1 ≤ |2 * (t:ℝ) - 1| := by
  have e : (2 * (t:ℝ) - 1) = ((2*t - 1 : ℤ) : ℝ) := by push_cast; ring
  rw [e, ← Int.cast_abs]
  have : (1:ℤ) ≤ |2*t - 1| := by
    rcases le_or_gt t 0 with h | h
    · rw [abs_of_neg (by omega)]; omega
    · rw [abs_of_pos (by omega)]; omega
  exact_mod_cast this

lemma abs_φ_le (t : ℤ) : |φ t| ≤ 2 := by
  unfold φ
  have := one_le_abs_two_mul_sub t
  rw [abs_div, abs_two, div_le_iff₀ (by linarith)]
  nlinarith

lemma h_sq_le (t : ℤ) : h t ^ 2 ≤ φ t - φ (t+1) + (if t = 0 then 4 else 0) := by
  by_cases ht : t = 0
  · subst ht; simp [h_zero, φ]; norm_num
  · simp only [ht, if_false, add_zero]
    have h1 : h t ^ 2 ≤ ((t:ℝ)^2)⁻¹ := by
      have := abs_h_le t
      calc h t ^ 2 = |h t|^2 := (sq_abs _).symm
        _ ≤ (|(t:ℝ)|⁻¹)^2 := by gcongr
        _ = ((t:ℝ)^2)⁻¹ := by rw [inv_pow, sq_abs]
    have ht1 : (1:ℝ) ≤ (t:ℝ)^2 := by
      have : (1:ℝ) ≤ |(t:ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs ht
      nlinarith [sq_abs (t:ℝ)]
    have a1 := one_le_abs_two_mul_sub t
    have a2 := one_le_abs_two_mul_sub (t+1)
    have a1' : 2 * (t:ℝ) - 1 ≠ 0 := by intro e; rw [e] at a1; norm_num at a1
    have a2' : 2 * (t:ℝ) + 1 ≠ 0 := by
      intro e; push_cast at a2; rw [show 2 * ((t:ℝ) + 1) - 1 = 2 * (t:ℝ) + 1 by ring, e] at a2
      norm_num at a2
    have e : φ t - φ (t+1) = 4 / (4 * (t:ℝ)^2 - 1) := by
      unfold φ; push_cast
      rw [show 2 * ((t:ℝ) + 1) - 1 = 2 * (t:ℝ) + 1 by ring, div_sub_div _ _ a1' a2']
      congr 1 <;> ring
    rw [e]
    refine h1.trans ?_
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by linarith)]
    linarith

lemma diag_le (a L : ℕ) : ∑ k ∈ Finset.range L, h ((k:ℤ) - a) ^ 2 ≤ 8 := by
  calc ∑ k ∈ Finset.range L, h ((k:ℤ) - a) ^ 2
      ≤ ∑ k ∈ Finset.range L, ((φ ((k:ℤ) - a) - φ (((k+1 : ℕ):ℤ) - a))
          + (if k = a then 4 else 0)) := by
        apply Finset.sum_le_sum; intro k _
        have := h_sq_le ((k:ℤ) - a)
        have e1 : ((k:ℤ) - a + 1) = (((k+1 : ℕ):ℤ) - a) := by push_cast; ring
        rw [e1] at this
        refine this.trans (le_of_eq ?_)
        congr 1
        by_cases hk : k = a
        · simp [hk]
        · have : ((k:ℤ) - a) ≠ 0 := by omega
          simp [hk, this]
    _ = (φ (((0:ℕ):ℤ) - a) - φ ((L:ℤ) - a)) + ∑ k ∈ Finset.range L, (if k = a then (4:ℝ) else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun k : ℕ => φ ((k:ℤ) - a))]
    _ ≤ 2 + 2 + 4 := by
        have b1 := abs_φ_le (((0:ℕ):ℤ) - a)
        have b2 := abs_φ_le ((L:ℤ) - a)
        have b3 : ∑ k ∈ Finset.range L, (if k = a then (4:ℝ) else 0) ≤ 4 := by
          rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
        have := abs_le.mp b1; have := abs_le.mp b2
        linarith
    _ = 8 := by norm_num


lemma sum_sym (a : ℕ) : ∑ k ∈ Finset.range (2*a+1), h ((k:ℤ) - a) = 0 := by
  have e := Finset.sum_range_reflect (fun k : ℕ => h ((k:ℤ) - a)) (2*a+1)
  have e2 : ∑ k ∈ Finset.range (2*a+1), h (((2*a+1-1-k : ℕ):ℤ) - a)
      = - ∑ k ∈ Finset.range (2*a+1), h ((k:ℤ) - a) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_range] at hk
    rw [← h_neg]; congr 1
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  linarith

lemma P_bound (n R c : ℕ) (hc : c < n) :
    |∑ k ∈ Finset.range (n + 2*R), h ((k:ℤ) - ((R:ℤ) + c))| ≤ n / (R+1) := by
  have ha : ((R:ℤ) + c) = ((R + c : ℕ):ℤ) := by push_cast; ring
  rw [ha]
  have hR : (0:ℝ) < R + 1 := by positivity
  rcases le_or_gt (2*(R+c)+1) (n+2*R) with hL | hL
  · rw [← Finset.sum_range_add_sum_Ico _ hL, sum_sym, zero_add]
    calc _ ≤ ∑ k ∈ Finset.Ico (2*(R+c)+1) (n+2*R), |h ((k:ℤ) - ((R+c : ℕ):ℤ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico (2*(R+c)+1) (n+2*R), ((R:ℝ)+1)⁻¹ := by
          apply Finset.sum_le_sum; intro k hk
          simp only [Finset.mem_Ico] at hk
          apply abs_h_le_of _ _ hR
          have : ((R:ℝ) + 1) ≤ ((((k:ℤ) - ((R+c : ℕ):ℤ)) : ℤ) : ℝ) := by
            have : (R:ℤ) + 1 ≤ (k:ℤ) - ((R+c : ℕ):ℤ) := by push_cast; omega
            exact_mod_cast this
          exact this.trans (le_abs_self _)
      _ = ((n + 2*R - (2*(R+c)+1) : ℕ) : ℝ) * ((R:ℝ)+1)⁻¹ := by simp
      _ ≤ n / (R+1) := by
          rw [div_eq_mul_inv]; gcongr; exact_mod_cast (by omega : n + 2*R - (2*(R+c)+1) ≤ n)
  · have e := Finset.sum_range_add_sum_Ico (fun k : ℕ => h ((k:ℤ) - ((R+c : ℕ):ℤ))) hL.le
    rw [sum_sym] at e
    have e' : ∑ k ∈ Finset.range (n + 2*R), h ((k:ℤ) - ((R+c : ℕ):ℤ))
        = - ∑ k ∈ Finset.Ico (n+2*R) (2*(R+c)+1), h ((k:ℤ) - ((R+c : ℕ):ℤ)) := by linarith
    rw [e', abs_neg]
    calc _ ≤ ∑ k ∈ Finset.Ico (n+2*R) (2*(R+c)+1), |h ((k:ℤ) - ((R+c : ℕ):ℤ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico (n+2*R) (2*(R+c)+1), ((R:ℝ)+1)⁻¹ := by
          apply Finset.sum_le_sum; intro k hk
          simp only [Finset.mem_Ico] at hk
          apply abs_h_le_of _ _ hR
          have : ((R:ℝ) + 1) ≤ ((((k:ℤ) - ((R+c : ℕ):ℤ)) : ℤ) : ℝ) := by
            have : (R:ℤ) + 1 ≤ (k:ℤ) - ((R+c : ℕ):ℤ) := by push_cast; omega
            exact_mod_cast this
          exact this.trans (le_abs_self _)
      _ = ((2*(R+c)+1 - (n+2*R) : ℕ) : ℝ) * ((R:ℝ)+1)⁻¹ := by simp
      _ ≤ n / (R+1) := by
          rw [div_eq_mul_inv]; gcongr; exact_mod_cast (by omega : 2*(R+c)+1 - (n+2*R) ≤ n)

lemma h_mul (s m : ℤ) :
    (m:ℝ) * (h s * h (s - m)) = if Even m then h (s - m) - h s else 0 := by
  unfold h
  by_cases hme : Even m
  · rw [if_pos hme]
    by_cases hs : Odd s
    · have hs2 : Odd (s - m) := by rw [Int.odd_sub]; exact iff_of_true hs hme
      rw [if_pos hs, if_pos hs2]
      have h1 : (s:ℝ) ≠ 0 := by
        have : s ≠ 0 := by rintro rfl; simp at hs
        exact_mod_cast this
      have h2 : ((s - m : ℤ):ℝ) ≠ 0 := by
        have : s - m ≠ 0 := by intro e; rw [e] at hs2; simp at hs2
        exact_mod_cast this
      push_cast at h2 ⊢
      field_simp
      ring
    · have hs2 : ¬ Odd (s - m) := by
        rw [Int.odd_sub]; intro hh; exact hs (hh.mpr hme)
      rw [if_neg hs, if_neg hs2]; simp
  · rw [if_neg hme]
    by_cases hs : Odd s
    · have hs2 : ¬ Odd (s - m) := by
        rw [Int.odd_sub]; intro hh; exact hme (hh.mp hs)
      rw [if_neg hs2]; simp
    · rw [if_neg hs]; simp


lemma offdiag (n R j j' : ℕ) (hj : j < n) (hj' : j' < n) (hne : j ≠ j') :
    |∑ k ∈ Finset.range (n + 2*R), h ((k:ℤ) - ((R:ℤ) + j)) * h ((k:ℤ) - ((R:ℤ) + j'))|
      ≤ 2 * n / (R+1) := by
  set m : ℤ := (j':ℤ) - j with hm
  have hm0 : m ≠ 0 := by omega
  have key : (m:ℝ) * ∑ k ∈ Finset.range (n + 2*R), h ((k:ℤ) - ((R:ℤ) + j)) * h ((k:ℤ) - ((R:ℤ) + j'))
      = if Even m then (∑ k ∈ Finset.range (n + 2*R), h ((k:ℤ) - ((R:ℤ) + j')))
          - ∑ k ∈ Finset.range (n + 2*R), h ((k:ℤ) - ((R:ℤ) + j)) else 0 := by
    rw [Finset.mul_sum]
    have : ∀ k : ℕ, (m:ℝ) * (h ((k:ℤ) - ((R:ℤ) + j)) * h ((k:ℤ) - ((R:ℤ) + j')))
        = if Even m then h ((k:ℤ) - ((R:ℤ) + j')) - h ((k:ℤ) - ((R:ℤ) + j)) else 0 := by
      intro k
      have e : (k:ℤ) - ((R:ℤ) + j') = ((k:ℤ) - ((R:ℤ) + j)) - m := by rw [hm]; ring
      rw [e]; exact h_mul _ _
    simp_rw [this]
    split_ifs
    · rw [Finset.sum_sub_distrib]
    · simp
  have hR : (0:ℝ) < R + 1 := by positivity
  have b : |(m:ℝ) * ∑ k ∈ Finset.range (n + 2*R), h ((k:ℤ) - ((R:ℤ) + j)) * h ((k:ℤ) - ((R:ℤ) + j'))|
      ≤ 2 * n / (R+1) := by
    rw [key]
    split_ifs
    · have b1 := P_bound n R j' hj'
      have b2 := P_bound n R j hj
      calc _ ≤ _ := abs_sub _ _
        _ ≤ (n:ℝ) / (R+1) + n / (R+1) := add_le_add b1 b2
        _ = 2 * n / (R+1) := by ring
    · simp; positivity
  have hm1 : (1:ℝ) ≤ |(m:ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm0
  rw [abs_mul] at b
  calc _ ≤ |(m:ℝ)| * |∑ k ∈ Finset.range (n + 2*R), h ((k:ℤ) - ((R:ℤ) + j)) * h ((k:ℤ) - ((R:ℤ) + j'))| :=
        le_mul_of_one_le_left (abs_nonneg _) hm1
    _ ≤ _ := b

lemma gram {ι : Type*} [Fintype ι] (s : Finset ℕ) (a : ℕ → ι → ℝ) (x : ι → ℝ) :
    ∑ k ∈ s, (∑ j, a k j * x j)^2 = ∑ j, ∑ j', x j * x j' * ∑ k ∈ s, a k j * a k j' := by
  simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j' _ => Finset.sum_congr rfl (fun k _ => by ring))

lemma quad_bound {ι : Type*} [Fintype ι] (G : ι → ι → ℝ) (x : ι → ℝ) (K : ℝ)
    (hsym : ∀ i j, G i j = G j i) (hrow : ∀ i, ∑ j, |G i j| ≤ K) :
    ∑ i, ∑ j, x i * x j * G i j ≤ K * ∑ i, x i ^ 2 := by
  have h1 : ∀ i j, x i * x j * G i j ≤ x i ^ 2 / 2 * |G i j| + x j ^ 2 / 2 * |G j i| := by
    intro i j
    rw [← hsym i j]
    calc x i * x j * G i j ≤ |x i * x j * G i j| := le_abs_self _
      _ = |x i| * |x j| * |G i j| := by rw [abs_mul, abs_mul]
      _ ≤ (x i ^ 2 / 2 + x j ^ 2 / 2) * |G i j| := by
          gcongr
          nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
      _ = _ := by ring
  have h2 : ∑ i, ∑ j, x j ^ 2 / 2 * |G j i| = ∑ i, ∑ j, x i ^ 2 / 2 * |G i j| := Finset.sum_comm
  have h3 : ∑ i, ∑ j, x i ^ 2 / 2 * |G i j| ≤ ∑ i, x i ^ 2 / 2 * K := by
    apply Finset.sum_le_sum; intro i _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hrow i) (by positivity)
  calc _ ≤ ∑ i, ∑ j, (x i ^ 2 / 2 * |G i j| + x j ^ 2 / 2 * |G j i|) := by
        apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _; exact h1 i j
    _ = ∑ i, ∑ j, x i ^ 2 / 2 * |G i j| + ∑ i, ∑ j, x j ^ 2 / 2 * |G j i| := by
        rw [← Finset.sum_add_distrib]; simp_rw [Finset.sum_add_distrib]
    _ ≤ ∑ i, x i ^ 2 / 2 * K + ∑ i, x i ^ 2 / 2 * K := by rw [h2]; exact add_le_add h3 h3
    _ = K * ∑ i, x i ^ 2 := by rw [Finset.mul_sum, ← Finset.sum_add_distrib]; congr 1; ext i; ring


lemma B_quad (n : ℕ) (x : Fin n → ℝ) :
    ∑ i : Fin n, (∑ j : Fin n, h ((i:ℤ) - (j:ℤ)) * x j)^2 ≤ 10 * ∑ j, x j ^ 2 := by
  set R := n * n + 1 with hRdef
  set F : ℕ → ℝ := fun k => (∑ j : Fin n, h ((k:ℤ) - ((R:ℤ) + ((j:ℕ):ℤ))) * x j)^2 with hF
  have step1 : ∑ i : Fin n, (∑ j : Fin n, h ((i:ℤ) - (j:ℤ)) * x j)^2
      ≤ ∑ k ∈ Finset.range (n + 2*R), F k := by
    have e1 : ∑ i : Fin n, (∑ j : Fin n, h ((i:ℤ) - (j:ℤ)) * x j)^2
        = ∑ i ∈ Finset.range n, F (R + i) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => F (R + i)) n]
      apply Finset.sum_congr rfl; intro i _
      simp only [hF]
      congr 2; ext j; congr 2; push_cast; ring
    have e2 : ∑ k ∈ Finset.range (n + 2*R), F k
        = (∑ k ∈ Finset.range R, F k + ∑ i ∈ Finset.range n, F (R + i))
          + ∑ k ∈ Finset.range R, F (R + n + k) := by
      rw [show n + 2*R = (R + n) + R by ring, Finset.sum_range_add, Finset.sum_range_add]
    have hF0 : ∀ k, 0 ≤ F k := fun k => sq_nonneg _
    rw [e1, e2]
    have := Finset.sum_nonneg (fun k (_ : k ∈ Finset.range R) => hF0 k)
    have := Finset.sum_nonneg (fun k (_ : k ∈ Finset.range R) => hF0 (R + n + k))
    linarith
  refine step1.trans ?_
  simp only [hF]
  rw [gram]
  apply quad_bound
  · intro i j; apply Finset.sum_congr rfl; intro k _; ring
  · intro j
    have hR : (0:ℝ) < R + 1 := by positivity
    calc _ ≤ ∑ j' : Fin n, ((if j' = j then (8:ℝ) else 0) + 2 * n / (R+1)) := by
          apply Finset.sum_le_sum; intro j' _
          by_cases hjj : j' = j
          · subst hjj
            simp only [if_true]
            have := diag_le (R + j') (n + 2*R)
            rw [abs_of_nonneg (Finset.sum_nonneg (fun k _ => mul_self_nonneg _))]
            have e : ∀ k : ℕ, h ((k:ℤ) - ((R:ℤ) + ((j':ℕ):ℤ))) * h ((k:ℤ) - ((R:ℤ) + ((j':ℕ):ℤ)))
                = h ((k:ℤ) - ((R + j' : ℕ):ℤ)) ^ 2 := by intro k; push_cast; ring
            simp_rw [e]
            have : (0:ℝ) ≤ 2 * n / (R+1) := by positivity
            linarith
          · rw [if_neg hjj, zero_add]
            exact offdiag n R j j' j.isLt j'.isLt (fun e => hjj (Fin.ext e.symm))
      _ = 8 + n * (2 * n / (R+1)) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
      _ ≤ 10 := by
          have : (n:ℝ) * (2 * n / (R+1)) ≤ 2 := by
            rw [mul_div_assoc', div_le_iff₀ hR]
            have : (R:ℝ) = n * n + 1 := by rw [hRdef]; push_cast; ring
            rw [this]; nlinarith
          linarith

noncomputable def Bm (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (-1:ℝ)^(i:ℕ) * h ((i:ℤ) - (j:ℤ))

lemma B_mulVec_sq (n : ℕ) (x : Fin n → ℝ) :
    ∑ i, (Matrix.mulVec (Bm n) x) i ^ 2 = ∑ i : Fin n, (∑ j : Fin n, h ((i:ℤ) - (j:ℤ)) * x j)^2 := by
  apply Finset.sum_congr rfl; intro i _
  simp only [Matrix.mulVec, dotProduct, Bm]
  simp_rw [mul_assoc]; rw [← Finset.mul_sum, mul_pow, ← pow_mul, mul_comm (i:ℕ) 2, pow_mul]
  simp

lemma B_norm_le (n : ℕ) : ‖Bm n‖ ≤ 4 := by
  apply opnorm_le _ 4 (by norm_num)
  intro x
  rw [B_mulVec_sq]
  have := B_quad n x
  have : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  nlinarith

lemma B_symm (n : ℕ) : (Bm n).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, Bm]
  have e : ((j:ℤ) - (i:ℤ)) = -((i:ℤ) - (j:ℤ)) := by ring
  rw [e, h_neg]
  by_cases ho : Odd ((i:ℤ) - (j:ℤ))
  · have : (-1:ℝ)^(j:ℕ) = - (-1:ℝ)^(i:ℕ) := by
      rcases Nat.even_or_odd (i:ℕ) with hi | hi <;> rcases Nat.even_or_odd (j:ℕ) with hj | hj
      · exfalso; obtain ⟨a, ha⟩ := ho; obtain ⟨b, hb⟩ := hi; obtain ⟨c, hc⟩ := hj; omega
      · rw [hi.neg_one_pow, hj.neg_one_pow]
      · rw [hi.neg_one_pow, hj.neg_one_pow]; norm_num
      · exfalso; obtain ⟨a, ha⟩ := ho; obtain ⟨b, hb⟩ := hi; obtain ⟨c, hc⟩ := hj; omega
    rw [this]; ring
  · simp [h, ho]


lemma schur {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → Fin n → ℝ) (K : ℝ) (hK : 0 < K)
    (hA : ∀ i j, |A i j| ≤ g i j) (hr : ∀ i, ∑ j, g i j ≤ K) (hc : ∀ j, ∑ i, g i j ≤ K)
    (x : Fin n → ℝ) : ∑ i, (Matrix.mulVec A x) i ^ 2 ≤ K ^ 2 * ∑ i, x i ^ 2 := by
  set y := Matrix.mulVec A x with hy
  have e : ∑ i, y i ^ 2 = ∑ i, ∑ j, y i * (A i j * x j) := by
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.mul_sum, sq]; congr 1
  have t : ∀ i j, 2 * K * (y i * (A i j * x j)) ≤ g i j * y i ^ 2 + K ^ 2 * (g i j * x j ^ 2) := by
    intro i j
    have hg : 0 ≤ g i j := (abs_nonneg _).trans (hA i j)
    have h1 : y i * (A i j * x j) ≤ |y i| * g i j * |x j| := by
      calc _ ≤ |y i * (A i j * x j)| := le_abs_self _
        _ = |y i| * |A i j| * |x j| := by rw [abs_mul, abs_mul]; ring
        _ ≤ _ := by gcongr; exact hA i j
    have h2 : 2 * K * (|y i| * |x j|) ≤ y i ^ 2 + K ^ 2 * x j ^ 2 := by
      nlinarith [sq_nonneg (|y i| - K * |x j|), sq_abs (y i), sq_abs (x j)]
    have h3 := mul_le_mul_of_nonneg_left h2 hg
    nlinarith
  have s1 : 2 * K * ∑ i, y i ^ 2 ≤ ∑ i, ∑ j, (g i j * y i ^ 2 + K ^ 2 * (g i j * x j ^ 2)) := by
    rw [e, Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro j _
    exact t i j
  have s2 : ∑ i, ∑ j, (g i j * y i ^ 2 + K ^ 2 * (g i j * x j ^ 2))
      = ∑ i, (∑ j, g i j) * y i ^ 2 + K ^ 2 * ∑ j, (∑ i, g i j) * x j ^ 2 := by
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]; congr 1
    apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_mul]
  have s3 : ∑ i, (∑ j, g i j) * y i ^ 2 ≤ ∑ i, K * y i ^ 2 :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _))
  have s4 : ∑ j, (∑ i, g i j) * x j ^ 2 ≤ ∑ j, K * x j ^ 2 :=
    Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _))
  rw [← Finset.mul_sum] at s3 s4
  have : K * ∑ i, y i ^ 2 ≤ K * (K ^ 2 * ∑ i, x i ^ 2) := by
    have := mul_le_mul_of_nonneg_left s4 (sq_nonneg K)
    nlinarith
  exact le_of_mul_le_mul_left this hK

noncomputable def Hr (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, ((i:ℝ) + 1)⁻¹

lemma Hr_eq (n : ℕ) : Hr n = (harmonic n : ℝ) := by
  simp [Hr, harmonic]

lemma Hr_mono {a b : ℕ} (hab : a ≤ b) : Hr a ≤ Hr b := by
  unfold Hr
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
  intro i _ _; positivity

lemma row_sum (n c : ℕ) :
    ∑ j ∈ Finset.range n, (if j < c then ((c:ℝ) - j)⁻¹ else 0) ≤ Hr n := by
  set d := min c n
  have t : ∀ j ∈ Finset.range n, (if j < c then ((c:ℝ) - j)⁻¹ else 0)
      ≤ (if j < d then ((d:ℝ) - j)⁻¹ else 0) := by
    intro j hj
    simp only [Finset.mem_range] at hj
    by_cases hjc : j < c
    · have hjd : j < d := by omega
      rw [if_pos hjc, if_pos hjd]
      apply inv_anti₀
      · have : (j:ℝ) < d := by exact_mod_cast hjd
        linarith
      · have : (d:ℝ) ≤ c := by exact_mod_cast (min_le_left c n)
        linarith
    · have hjd : ¬ j < d := by omega
      rw [if_neg hjc, if_neg hjd]
  refine (Finset.sum_le_sum t).trans ?_
  have hdn : d ≤ n := min_le_right c n
  rw [← Finset.sum_range_add_sum_Ico _ hdn]
  have z : ∑ j ∈ Finset.Ico d n, (if j < d then ((d:ℝ) - j)⁻¹ else 0) = 0 := by
    apply Finset.sum_eq_zero; intro j hj; simp only [Finset.mem_Ico] at hj
    rw [if_neg (by omega)]
  rw [z, add_zero]
  have r : ∑ j ∈ Finset.range d, (if j < d then ((d:ℝ) - j)⁻¹ else 0) = Hr d := by
    unfold Hr
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl; intro j hj
    simp only [Finset.mem_range] at hj
    rw [if_pos (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring_nf
  rw [r]; exact Hr_mono hdn

lemma col_sum (n j : ℕ) (hj : j < n) :
    ∑ i ∈ Finset.range n, (if j < i then ((i:ℝ) - j)⁻¹ else 0) ≤ Hr n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = (j+1) + m := ⟨n - (j+1), by omega⟩
  rw [Finset.sum_range_add]
  have z : ∑ i ∈ Finset.range (j+1), (if j < i then ((i:ℝ) - j)⁻¹ else 0) = 0 := by
    apply Finset.sum_eq_zero; intro i hi; simp only [Finset.mem_range] at hi
    rw [if_neg (by omega)]
  rw [z, zero_add]
  have r : ∑ k ∈ Finset.range m, (if j < j + 1 + k then (((j+1+k : ℕ):ℝ) - j)⁻¹ else 0) = Hr m := by
    unfold Hr
    apply Finset.sum_congr rfl; intro k _
    rw [if_pos (by omega)]; push_cast; ring_nf
  rw [r]; exact Hr_mono (by omega)


noncomputable def Lm (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if j ≤ i then Bm n i j else 0

lemma L_norm_le (n : ℕ) (hn : 1 ≤ n) : ‖Lm n‖ ≤ Hr n := by
  have hH : 0 < Hr n := by
    unfold Hr
    exact Finset.sum_pos (fun i _ => by positivity) (by simp; omega)
  apply opnorm_le _ _ hH.le
  intro x
  apply schur (Lm n) (fun i j => if (j:ℕ) < i then ((i:ℝ) - j)⁻¹ else 0) _ hH
  · intro i j
    simp only [Lm, Bm]
    by_cases hji : j ≤ i
    · rw [if_pos hji]
      by_cases hlt : (j:ℕ) < i
      · rw [if_pos hlt, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        refine (abs_h_le _).trans (le_of_eq ?_)
        push_cast
        rw [abs_of_pos]
        have : (j:ℝ) < i := by exact_mod_cast hlt
        linarith
      · have : (i:ℕ) = j := by
          have := Fin.le_iff_val_le_val.mp hji; omega
        rw [if_neg hlt, this, sub_self, h_zero]; simp
    · rw [if_neg hji]
      have : ¬ (j:ℕ) < i := by
        intro hh; exact hji (Fin.le_iff_val_le_val.mpr hh.le)
      rw [if_neg this]; simp
  · intro i
    rw [Fin.sum_univ_eq_sum_range (fun j => if j < (i:ℕ) then ((i:ℝ) - j)⁻¹ else 0) n]
    exact row_sum n i
  · intro j
    rw [Fin.sum_univ_eq_sum_range (fun i => if (j:ℕ) < i then ((i:ℝ) - j)⁻¹ else 0) n]
    exact col_sum n j j.isLt

noncomputable def O (i : ℕ) : ℝ := ∑ t ∈ Finset.range (i+1), h (t:ℤ)

lemma h_odd_nat (k : ℕ) : h (((2*k+1 : ℕ)) : ℤ) = ((2*(k:ℝ)+1))⁻¹ := by
  unfold h
  have : Odd (((2*k+1 : ℕ)) : ℤ) := by push_cast; exact odd_two_mul_add_one _
  rw [if_pos this]; push_cast; ring

lemma h_even_nat (k : ℕ) : h (((2*k+2 : ℕ)) : ℤ) = 0 := by
  unfold h
  have : ¬ Odd (((2*k+2 : ℕ)) : ℤ) := by
    rw [Int.not_odd_iff_even]; push_cast; exact ⟨k+1, by ring⟩
  rw [if_neg this]

lemma O_even (k : ℕ) : Hr (2*k) / 2 ≤ O (2*k) := by
  induction k with
  | zero => simp [Hr, O, h_zero]
  | succ k ih =>
    have e1 : O (2*(k+1)) = O (2*k) + h (((2*k+1 : ℕ)) : ℤ) + h (((2*k+2 : ℕ)) : ℤ) := by
      simp only [O]
      rw [show 2*(k+1)+1 = (2*k+1) + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
    have e2 : Hr (2*(k+1)) = Hr (2*k) + ((2*(k:ℝ)+1))⁻¹ + ((2*(k:ℝ)+1)+1)⁻¹ := by
      simp only [Hr]
      rw [show 2*(k+1) = 2*k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
      push_cast; ring_nf
    rw [e1, e2, h_odd_nat, h_even_nat]
    have : ((2*(k:ℝ)+1)+1)⁻¹ ≤ ((2*(k:ℝ)+1))⁻¹ := inv_anti₀ (by positivity) (by linarith)
    linarith

lemma O_ge (i : ℕ) : Hr i / 2 ≤ O i := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
  · exact O_even k
  · have e1 : O (2*k+1) = O (2*k) + h (((2*k+1 : ℕ)) : ℤ) := by
      simp only [O]; rw [Finset.sum_range_succ]
    have e2 : Hr (2*k+1) = Hr (2*k) + ((2*(k:ℝ)+1))⁻¹ := by
      simp only [Hr]; rw [Finset.sum_range_succ]; push_cast; ring_nf
    rw [e1, e2, h_odd_nat]
    have := O_even k
    have : 0 < ((2*(k:ℝ)+1))⁻¹ := by positivity
    linarith

lemma sum_Hr (n : ℕ) : ∑ i ∈ Finset.range n, Hr i = n * Hr n - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have : Hr (n+1) = Hr n + ((n:ℝ)+1)⁻¹ := by simp only [Hr]; rw [Finset.sum_range_succ]
    rw [this]; push_cast
    field_simp
    ring

lemma L_mulVec_one (n : ℕ) (i : Fin n) :
    (Matrix.mulVec (Lm n) (fun _ => 1)) i = (-1:ℝ)^(i:ℕ) * O i := by
  simp only [Matrix.mulVec, dotProduct, Lm, Bm, mul_one]
  have e : (∑ j : Fin n, if j ≤ i then (-1:ℝ)^(i:ℕ) * h ((i:ℤ) - ((j:ℕ):ℤ)) else 0)
      = ∑ j ∈ Finset.range n, (if j ≤ (i:ℕ) then (-1:ℝ)^(i:ℕ) * h ((i:ℤ) - (j:ℤ)) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => if j ≤ (i:ℕ) then (-1:ℝ)^(i:ℕ) * h ((i:ℤ) - (j:ℤ)) else 0) n]
    apply Finset.sum_congr rfl; intro j _
    simp only [Fin.le_iff_val_le_val]
  rw [e, ← Finset.sum_filter]
  have : (Finset.range n).filter (fun j => j ≤ (i:ℕ)) = Finset.range ((i:ℕ)+1) := by
    ext j; simp; omega
  rw [this, ← Finset.mul_sum, O]
  congr 1
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl; intro j hj
  simp only [Finset.mem_range] at hj
  congr 1
  rw [Nat.cast_sub (by omega)]; push_cast; ring


lemma Hr_pos (n : ℕ) (hn : 1 ≤ n) : 1 ≤ Hr n := by
  have : Hr 1 = 1 := by simp [Hr]
  rw [← this]; exact Hr_mono hn

lemma L_norm_ge (n : ℕ) (hn : 1 ≤ n) : (Hr n - 1) / 2 ≤ ‖Lm n‖ := by
  have h1 := sum_le_opnorm (Lm n) (fun _ => 1)
  simp_rw [L_mulVec_one, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul] at h1
  simp only [neg_one_sq, one_pow, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h1
  have cs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun i : Fin n => O i)
  simp only [Finset.card_univ, Fintype.card_fin] at cs
  have hs : ∑ i : Fin n, O i = ∑ i ∈ Finset.range n, O i := Fin.sum_univ_eq_sum_range O n
  have hlow : (n:ℝ) * (Hr n - 1) / 2 ≤ ∑ i : Fin n, O i := by
    rw [hs]
    calc (n:ℝ) * (Hr n - 1) / 2 = (∑ i ∈ Finset.range n, Hr i) / 2 := by rw [sum_Hr]; ring
      _ = ∑ i ∈ Finset.range n, Hr i / 2 := by rw [Finset.sum_div]
      _ ≤ _ := Finset.sum_le_sum (fun i _ => O_ge i)
  have hH := Hr_pos n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have a0 : 0 ≤ (n:ℝ) * (Hr n - 1) / 2 := by
    apply div_nonneg _ (by norm_num); apply mul_nonneg (by linarith) (by linarith)
  have h2 : ((n:ℝ) * (Hr n - 1) / 2) ^ 2 ≤ (n:ℝ) * ((n:ℝ) * ‖Lm n‖ ^ 2) := by
    calc _ ≤ (∑ i : Fin n, O i) ^ 2 := pow_le_pow_left₀ a0 hlow 2
      _ ≤ (n:ℝ) * ∑ i : Fin n, O i ^ 2 := cs
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          linarith
  have h3 : ((Hr n - 1) / 2) ^ 2 ≤ ‖Lm n‖ ^ 2 := by
    have e : ((n:ℝ) * (Hr n - 1) / 2) ^ 2 = (n:ℝ)^2 * ((Hr n - 1) / 2) ^ 2 := by ring
    have e2 : (n:ℝ) * ((n:ℝ) * ‖Lm n‖ ^ 2) = (n:ℝ)^2 * ‖Lm n‖ ^ 2 := by ring
    rw [e, e2] at h2
    exact le_of_mul_le_mul_left h2 (by positivity)
  by_contra hc
  rw [not_le] at hc
  nlinarith [norm_nonneg (Lm n)]

lemma B_norm_ge (n : ℕ) (hn : 2 ≤ n) : 1 ≤ ‖Bm n‖ := by
  have h1 := sum_le_opnorm (Bm n) (Pi.single (⟨0, by omega⟩ : Fin n) 1)
  have e1 : ∑ i : Fin n, (Pi.single (⟨0, by omega⟩ : Fin n) (1:ℝ) : Fin n → ℝ) i ^ 2 = 1 := by
    simp [Pi.single_apply]
  rw [e1, mul_one, Matrix.mulVec_single_one] at h1
  change ∑ i, (Bm n i ⟨0, by omega⟩) ^ 2 ≤ _ at h1
  have h2 : (Bm n ⟨1, by omega⟩ ⟨0, by omega⟩) ^ 2 ≤ ∑ i, (Bm n i ⟨0, by omega⟩) ^ 2 :=
    Finset.single_le_sum (f := fun i => (Bm n i ⟨0, by omega⟩) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ _)
  have e2 : Bm n ⟨1, by omega⟩ ⟨0, by omega⟩ = -1 := by
    simp [Bm, h]
  rw [e2] at h2
  have : (1:ℝ) ≤ ‖Bm n‖ ^ 2 := by nlinarith
  nlinarith [norm_nonneg (Bm n)]

end W249

theorem OMA.solution : type_of% @OMA.S_mo_389690.main := by
  refine ⟨W249.Bm, W249.B_symm, 1/16, 2, by norm_num, by norm_num, 8, ?_⟩
  intro n hn L
  have hL : L = W249.Lm n := rfl
  rw [hL]
  have hn1 : 1 ≤ n := by omega
  have hB1 := W249.B_norm_ge n (by omega)
  have hB4 := W249.B_norm_le n
  have hLu := W249.L_norm_le n hn1
  have hLl := W249.L_norm_ge n hn1
  have hn8 : (8:ℝ) ≤ n := by exact_mod_cast hn
  have hlog1 : 1 ≤ Real.log n := by
    have he := Real.exp_one_lt_d9
    have : Real.exp 1 ≤ n := by linarith
    calc (1:ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log n := Real.log_le_log (Real.exp_pos 1) this
  have hHu : W249.Hr n ≤ 1 + Real.log n := by
    rw [W249.Hr_eq]; exact harmonic_le_one_add_log n
  have hHl : Real.log n ≤ W249.Hr n := by
    rw [W249.Hr_eq]
    refine le_trans ?_ (log_add_one_le_harmonic n)
    apply Real.log_le_log (by linarith)
    push_cast; linarith
  have hH2 : 2 ≤ W249.Hr n := by
    have : W249.Hr 4 = 25/12 := by
      simp [W249.Hr, Finset.sum_range_succ]; norm_num
    have := W249.Hr_mono (show 4 ≤ n by omega)
    linarith
  refine ⟨by linarith, ?_, ?_⟩
  · have : 1/16 * ‖W249.Bm n‖ * Real.log n ≤ 1/16 * 4 * Real.log n := by
      apply mul_le_mul_of_nonneg_right _ (by linarith); linarith
    linarith
  · have : 2 * 1 * Real.log n ≤ 2 * ‖W249.Bm n‖ * Real.log n := by
      apply mul_le_mul_of_nonneg_right _ (by linarith); linarith
    linarith
