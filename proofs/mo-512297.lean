import OMAStatements.S_mo_512297

/-!
Lozio. Oversample sufficiently that the power P^(2n) is recovered by
discrete Fourier inversion, while the grid size is at most 2^(2n).
Taking roots then gives a norming constant of two.
-/

open OMA.S_mo_512297 Polynomial
open Finset

namespace Lozio

lemma grid_sum {m : ℕ} (hm : 0 < m) {u : ℂ} (hu : IsPrimitiveRoot u m)
    {i k : ℕ} (hi : i < m) (hk : k < m) :
    ∑ j ∈ range m, (u^k / u^i)^j = if k = i then (m:ℂ) else 0 := by
  have hn := hu.ne_zero hm.ne'
  split
  · next e =>
    subst k
    simp [div_self (pow_ne_zero i hn)]
  · next h =>
    have hne : u^k / u^i ≠ 1 :=
      fun h1 => h (hu.pow_inj hk hi ((div_eq_one_iff_eq (pow_ne_zero i hn)).mp h1))
    have hpow : (u^k / u^i)^m = 1 := by
      rw [div_pow, ← pow_mul, Nat.mul_comm k, pow_mul,
        ← pow_mul u i, Nat.mul_comm i, pow_mul,hu.pow_eq_one]
      simp
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hne)
    rw [geom_sum_mul,hpow,sub_self]

lemma recover {m : ℕ} (hm : 0 < m) {u : ℂ} (hu : IsPrimitiveRoot u m)
    (P : ℂ[X]) (hP : P.natDegree < m) (i : ℕ) (hi : i < m) :
    (∑ j ∈ range m, P.eval (u^j) / (u^i)^j) = P.coeff i * m := by
  calc
    _ = ∑ j ∈ range m, ∑ k ∈ range m, P.coeff k * (u^k / u^i)^j := by
      apply sum_congr rfl
      intro j _
      rw [eval_eq_sum_range' hP,Finset.sum_div]
      apply sum_congr rfl
      intro k _
      rw [div_pow, ← pow_mul, Nat.mul_comm j, pow_mul, mul_div_assoc]
    _ = _ := by
      rw [sum_comm]
      simp_rw [← mul_sum]
      rw [sum_eq_single i]
      · simp [grid_sum hm hu hi hi]
      · intro k hk hne
        rw [grid_sum hm hu hi (mem_range.mp hk),if_neg hne,mul_zero]
      · simp [hi]

lemma grid_bound {m : ℕ} (hm : 0 < m) {u : ℂ} (hu : IsPrimitiveRoot u m)
    (P : ℂ[X]) (hP : P.natDegree < m) (r : ℝ)
    (hr : ∀ j < m, ‖P.eval (u^j)‖ ≤ r) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖P.eval z‖ ≤ m * r := by
  have hn := hu.norm'_eq_one hm.ne'
  have coeff (i : ℕ) (hi : i < m) : ‖P.coeff i‖ ≤ r := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < m by positivity)
    rw [← Complex.norm_natCast, ← norm_mul,← recover hm hu P hP i hi]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _j ∈ range m, r := by
        apply sum_le_sum
        intro j hj
        simpa [norm_div,norm_pow,hn] using hr j (mem_range.mp hj)
      _ = _ := by simp [mul_comm]
  rw [eval_eq_sum_range' hP]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ range m, r := by
      apply sum_le_sum
      intro i hi
      rw [norm_mul,norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans
        (coeff i (mem_range.mp hi))
    _ = _ := by simp

lemma count_bound {n : ℕ} (hn : 1 ≤ n) : count n ≤ 2^(2*n) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [count]
  | succ n hn ih =>
    rw [Nat.mul_succ, pow_add]
    unfold count at ih ⊢
    nlinarith

lemma at_grid (n : ℕ) (j : ℕ) : ‖node n j‖ = 1 := by
  have h := Complex.isPrimitiveRoot_exp (count n) (by unfold count; omega)
  rw [node,norm_pow,h.norm'_eq_one (by unfold count; omega),one_pow]

lemma sampling {n : ℕ} (hn : 1 ≤ n) (P : ℂ[X]) (r : ℝ) (hp : P.natDegree ≤ n)
    (hr : 0 ≤ r) (h : ∀ j < count n, ‖P.eval (node n j)‖ ≤ r)
    (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖P.eval z‖ ≤ 2*r := by
  have hm : 0 < count n := by unfold count; omega
  have hu := Complex.isPrimitiveRoot_exp (count n) hm.ne'
  have hd : (P^(2*n)).natDegree < count n := by
    rw [natDegree_pow]
    unfold count
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ hp)
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (show 2*n ≠ 0 by omega)).mp
  rw [← norm_pow, ← eval_pow, mul_pow]
  apply (grid_bound hm hu (P^(2*n)) hd (r^(2*n)) _ z hz).trans
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast count_bound hn) (by positivity)
  · intro j hj
    rw [eval_pow,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h j hj) _

lemma choose_fit (n : ℕ) (s : ℕ → ℂ) {η : ℝ} (hη : 0 < η) :
    ∃ P, Fit n s η P := by
  let R : Set ℝ := {r | ∃ P, Meets n s P r}
  have hr : R.Nonempty := by
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image (range (count n)) (fun k => ‖s k‖)
      (by simp [count])
    refine ⟨‖s j‖,0,by simp,norm_nonneg _,?_⟩
    intro k hk
    simpa using hj k (mem_range.mpr hk)
  have hlo : BddBelow R := by
    use 0
    rintro r ⟨P,hP⟩
    exact hP.2.1
  obtain ⟨r,⟨P,hP⟩,he⟩ := exists_lt_of_csInf_lt hr (lt_add_of_pos_right _ hη)
  exact ⟨P,r,hP,fun Q b hQ => he.le.trans
    (add_le_add_left (csInf_le hlo (show b ∈ R from ⟨Q,hQ⟩)) _)⟩

lemma error_bound {n : ℕ} (hn : 1 ≤ n) {s : ℕ → ℂ} {F : ℂ → ℂ}
    {P : ℂ[X]} {η δ ε : ℝ} (hP : Fit n s η P)
    (hnoise : Noise n s F δ) (hcomp : Benchmark n F ε) :
    Uniform F P (5*ε + 4*δ + 2*η) := by
  obtain ⟨r,⟨hp,hr,hps⟩,hfit⟩ := hP
  obtain ⟨he,Q,hq,hu⟩ := hcomp
  obtain ⟨hd,hfs⟩ := hnoise
  have hc : Meets n s Q (ε+δ) := by
    refine ⟨hq,add_nonneg he hd,?_⟩
    intro j hj
    exact (norm_sub_le_norm_sub_add_norm_sub _ (F (node n j)) _).trans
      (add_le_add (hu _ (at_grid n j).le) (hfs j hj))
  have b := hfit Q _ hc
  have hdiff (j : ℕ) (hj : j < count n) :
      ‖(P-Q).eval (node n j)‖ ≤ r + (ε+δ) := by
    rw [eval_sub]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (s j) _).trans
    rw [norm_sub_rev (s j)]
    exact add_le_add (hps j hj) (hc.2.2 j hj)
  intro z hz
  have he' := sampling hn (P-Q) (r+(ε+δ)) ((natDegree_sub_le _ _).trans (max_le hp hq))
    (by positivity) hdiff z hz
  rw [eval_sub] at he'
  apply (norm_sub_le_norm_sub_add_norm_sub _ (Q.eval z) _).trans
  linarith [hu z hz]

end Lozio

open Lozio in
theorem OMA.solution : type_of% @OMA.S_mo_512297.main := by
  intro n hn
  refine ⟨sampling hn,?_⟩
  intro s t η hη
  obtain ⟨P,hP⟩ := choose_fit n s hη
  obtain ⟨Q,hQ⟩ := choose_fit n t hη
  refine ⟨⟨P,Q,hP,hQ⟩,?_⟩
  intro A B ha hb F G δ ε hs ht hf hg b
  have ea := error_bound hn ha hs hf
  have eb := error_bound hn hb ht hg
  refine ⟨ea,eb,fun z w hz hw => ?_⟩
  rw [sub_sub_sub_comm,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (ea z hz) (eb w hw))
