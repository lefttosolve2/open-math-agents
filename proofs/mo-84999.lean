import OMAStatements.S_mo_84999

open OMA.S_mo_84999
open Finset

namespace OMA.P_mo_84999

lemma strict_bound {X : Type} [Fintype X] (P Q : X → ℝ)
    (hp : ∀ x, 0 < P x) (hq : ∀ x, 0 < Q x)
    (hP : ∑ x, P x = 1) (hQ : ∑ x, Q x = 1) (hne : P ≠ Q)
    (B : ℝ) (hB : B = ∑ x, Real.sqrt (P x * Q x)) (hb : 0 < B) :
    -2 * Real.log B < ∑ x, P x * Real.log (P x / Q x) := by
  classical
  let r (x : X) := Real.sqrt (P x * Q x)
  have hr (x : X) : 0 < r x := Real.sqrt_pos.mpr (mul_pos (hp x) (hq x))
  have hrs (x : X) : r x ^ 2 = P x * Q x := Real.sq_sqrt (mul_pos (hp x) (hq x)).le
  have hdiff : ∃ x, r x / (B * P x) ≠ 1 := by
    by_contra! he
    have heq (x : X) : r x = B * P x := by
      simpa using (div_eq_iff (mul_pos hb (hp x)).ne').mp (he x)
    have hprop (x : X) : Q x = B ^ 2 * P x := by
      have hs := hrs x
      rw [heq x] at hs
      apply (mul_left_cancel₀ (hp x).ne')
      calc
        P x * Q x = (B * P x) ^ 2 := hs.symm
        _ = P x * (B ^ 2 * P x) := by ring
    have hB2 : B ^ 2 = 1 := by
      calc
        B ^ 2 = B ^ 2 * ∑ x, P x := by rw [hP, mul_one]
        _ = ∑ x, B ^ 2 * P x := Finset.mul_sum _ _ _
        _ = ∑ x, Q x := sum_congr rfl (fun x _ => (hprop x).symm)
        _ = 1 := hQ
    apply hne
    funext x
    rw [hprop, hB2, one_mul]
  have ht (x : X) : 0 < r x / (B * P x) := div_pos (hr x) (mul_pos hb (hp x))
  have hsum : (∑ x, P x * Real.log (r x / (B * P x))) <
      ∑ x, P x * (r x / (B * P x) - 1) := by
    apply Finset.sum_lt_sum
    · intro x _
      exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (ht x)) (hp x).le
    · obtain ⟨x, hx⟩ := hdiff
      exact ⟨x, mem_univ _, mul_lt_mul_of_pos_left
        (Real.log_lt_sub_one_of_pos (ht x) hx) (hp x)⟩
  have hright : (∑ x, P x * (r x / (B * P x) - 1)) = 0 := by
    calc
      _ = ∑ x, (r x / B - P x) := by
        apply sum_congr rfl
        intro x _
        field_simp [hb.ne', (hp x).ne']
      _ = 0 := by
        rw [sum_sub_distrib, ← sum_div, hP]
        change (∑ x, Real.sqrt (P x * Q x)) / B - 1 = 0
        rw [← hB, div_self hb.ne', sub_self]
  rw [hright] at hsum
  have hlog (x : X) :
      Real.log (r x / (B * P x)) =
      -Real.log (P x / Q x) / 2 - Real.log B := by
    rw [Real.log_div (hr x).ne' (mul_pos hb (hp x)).ne',
      Real.log_mul hb.ne' (hp x).ne', Real.log_div (hp x).ne' (hq x).ne']
    dsimp [r]
    rw [Real.log_sqrt (mul_pos (hp x) (hq x)).le,
      Real.log_mul (hp x).ne' (hq x).ne']
    ring
  simp_rw [hlog, mul_sub] at hsum
  rw [sum_sub_distrib, ← sum_mul, hP, one_mul] at hsum
  have heq : (∑ x, P x * (-Real.log (P x / Q x) / 2)) =
      -(∑ x, P x * Real.log (P x / Q x)) / 2 := by
    rw [← sum_neg_distrib, sum_div]
    apply sum_congr rfl
    intro x _
    ring
  rw [heq] at hsum
  linarith

lemma tensor_sum {X : Type} [Fintype X] (P : X → ℝ) (n : ℕ) :
    (∑ x : Fin n → X, ∏ i, P (x i)) = (∑ x, P x) ^ n := by
  classical
  simpa only [Fintype.piFinset_univ] using
    (Finset.sum_pow' (Finset.univ : Finset X) P n).symm

lemma error_bound {Y : Type} [Fintype Y] [DecidableEq Y] (P Q r : Y → ℝ)
    (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x)
    (hP : ∑ x, P x = 1) (hQ : ∑ x, Q x = 1)
    (hr : ∀ x, r x ^ 2 = P x * Q x) (A : Finset Y) :
    (∑ x, r x) ^ 2 ≤ 2 * ((∑ x ∈ Aᶜ, P x) + ∑ x ∈ A, Q x) := by
  let f (x : Y) := if x ∈ A then Q x else P x
  let g (x : Y) := if x ∈ A then P x else Q x
  have hf (x : Y) : 0 ≤ f x := by dsimp [f]; split_ifs <;> first | exact hp x | exact hq x
  have hg (x : Y) : 0 ≤ g x := by dsimp [g]; split_ifs <;> first | exact hp x | exact hq x
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (f := f) (g := g) (r := r) (fun x _ => hf x) (fun x _ => hg x) (by
      intro x _
      rw [hr]
      dsimp [f, g]
      split_ifs <;> simp [mul_comm])
  have hgl : (∑ x, g x) ≤ 2 := calc
    _ ≤ ∑ x, (P x + Q x) := by
      apply sum_le_sum
      intro x _
      dsimp [g]
      split_ifs <;> linarith [hp x, hq x]
    _ = 2 := by rw [sum_add_distrib, hP, hQ]; norm_num
  have hfe : (∑ x, f x) = (∑ x ∈ Aᶜ, P x) + ∑ x ∈ A, Q x := by
    rw [← Finset.sum_compl_add_sum A]
    congr 1 <;> apply sum_congr rfl <;> intro x hx
    · simp [f, Finset.mem_compl.mp hx]
    · simp [f, hx]
  calc
    _ ≤ (∑ x, f x) * ∑ x, g x := hcs
    _ ≤ (∑ x, f x) * 2 := mul_le_mul_of_nonneg_left hgl (sum_nonneg fun x _ => hf x)
    _ = _ := by rw [hfe]; ring

end OMA.P_mo_84999

open OMA.P_mo_84999

theorem OMA.solution : type_of% @OMA.S_mo_84999.main := by
  intro X _ _ P Q hp hq hP hQ hne p q hpp hqq
  classical
  let r (x : X) := Real.sqrt (P x * Q x)
  let B := ∑ x, r x
  have hx : Nonempty X := by
    by_contra! h
    apply hne
    funext x
    exact (h.false x).elim
  have hb : 0 < B := sum_pos (fun x _ => Real.sqrt_pos.mpr (mul_pos (hp x) (hq x)))
    (Finset.univ_nonempty_iff.mpr hx)
  refine ⟨-2 * Real.log B, lt_min ?_ ?_, ?_⟩
  · exact strict_bound P Q hp hq hP hQ hne B rfl hb
  · exact strict_bound Q P hq hp hQ hP hne.symm B
      (sum_congr rfl fun x _ => by simp [r, mul_comm]) hb
  · intro n A
    let U (x : Fin n → X) := ∏ i, P (x i)
    let V (x : Fin n → X) := ∏ i, Q (x i)
    let R (x : Fin n → X) := ∏ i, r (x i)
    have hu (x : Fin n → X) : 0 ≤ U x := prod_nonneg fun i _ => (hp _).le
    have hv (x : Fin n → X) : 0 ≤ V x := prod_nonneg fun i _ => (hq _).le
    have hU : ∑ x, U x = 1 := by change (∑ x : Fin n → X, ∏ i, P (x i)) = 1; rw [tensor_sum, hP, one_pow]
    have hV : ∑ x, V x = 1 := by change (∑ x : Fin n → X, ∏ i, Q (x i)) = 1; rw [tensor_sum, hQ, one_pow]
    have hR : ∑ x, R x = B ^ n := tensor_sum r n
    have hrs (x : Fin n → X) : R x ^ 2 = U x * V x := by
      dsimp [R, U, V, r]
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      exact Real.sq_sqrt (mul_pos (hp _) (hq _)).le
    have he := error_bound U V R hu hv hU hV hrs A
    rw [hR] at he
    have hexp : Real.exp (-((n : ℝ) * (-2 * Real.log B))) = (B ^ n) ^ 2 := by
      rw [show -((n : ℝ) * (-2 * Real.log B)) = (n : ℝ) * Real.log B + (n : ℝ) * Real.log B by ring,
        Real.exp_add, Real.exp_nat_mul, Real.exp_log hb, pow_two]
    rw [hexp]
    change min p q / 2 * (B ^ n) ^ 2 ≤ p * (∑ x ∈ Aᶜ, U x) + q * ∑ x ∈ A, V x
    have hm : 0 ≤ min p q := le_min hpp.le hqq.le
    have ha : 0 ≤ ∑ x ∈ Aᶜ, U x := sum_nonneg fun x _ => hu x
    have hc : 0 ≤ ∑ x ∈ A, V x := sum_nonneg fun x _ => hv x
    have h1 := mul_le_mul_of_nonneg_right (min_le_left p q) ha
    have h2 := mul_le_mul_of_nonneg_right (min_le_right p q) hc
    have h3 := mul_le_mul_of_nonneg_left he (show 0 ≤ min p q / 2 by positivity)
    linarith
