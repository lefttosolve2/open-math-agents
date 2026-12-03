import OMAStatements.S_mo_204519

namespace OMA.X_mo_204519

open OMA.S_mo_204519 Finset
open scoped BigOperators

abbrev V (n : ℕ) := Fin n → ZMod 2

def support {n : ℕ} (f : V n → Bool) : Finset (V n) :=
  univ.filter fun x => f x = true

lemma dot_add_left {n : ℕ} (x y a : V n) : dot (x + y) a = dot x a + dot y a := by
  simp only [dot, Pi.add_apply, add_mul, sum_add_distrib]

lemma dot_sub_left {n : ℕ} (x y a : V n) : dot (x - y) a = dot x a - dot y a := by
  simp only [dot, Pi.sub_apply, sub_mul, sum_sub_distrib]

lemma dot_sub_right {n : ℕ} (x a b : V n) : dot x (a - b) = dot x a - dot x b := by
  simp only [dot, Pi.sub_apply, mul_sub, sum_sub_distrib]

lemma dot_single {n : ℕ} (j : Fin n) (a : V n) :
    dot (Pi.single j 1) a = a j := by
  simp [dot, Pi.single_apply, ite_mul]

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  exact (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x

lemma sign_flip (x : ZMod 2) : sign (x + 1) = -sign x := by
  exact (by decide : ∀ y : ZMod 2, sign (y + 1) = -sign y) x

lemma sign_abs (x : ZMod 2) : |sign x| = 1 := by
  unfold sign
  split <;> norm_num

lemma cancel_nonzero {n : ℕ} (γ : V n) (hγ : γ ≠ 0) :
    (∑ x : V n, sign (dot x γ)) = 0 := by
  classical
  have h : ∃ j, γ j ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hγ (funext hn)
  obtain ⟨j, hj⟩ := h
  have hj' : γ j = 1 := (zmod2_cases (γ j)).resolve_left hj
  let e : V n ≃ V n := Equiv.addRight (Pi.single j 1)
  have he (x : V n) : sign (dot (e x) γ) = -sign (dot x γ) := by
    change sign (dot (x + Pi.single j 1) γ) = _
    rw [dot_add_left, dot_single, hj', sign_flip]
  have hs := e.sum_comp (fun x => sign (dot x γ))
  simp only [he, sum_neg_distrib] at hs
  omega

lemma walsh_split {n : ℕ} (f : V n → Bool) (γ : V n) :
    walsh f γ = (∑ x, sign (dot x γ)) -
      2 * ∑ x ∈ support f, sign (dot x γ) := by
  classical
  have h (x : V n) : (if f x then -1 else (1 : ℤ)) * sign (dot x γ) =
      sign (dot x γ) - (if f x = true then 2 * sign (dot x γ) else 0) := by
    cases f x <;> simp <;> try ring
  simp only [walsh, h, sum_sub_distrib]
  rw [← sum_filter, ← Finset.mul_sum]
  rfl

lemma zero_coeff {n : ℕ} (f : V n → Bool) :
    walsh f 0 = (2 : ℤ)^n - 2 * (support f).card := by
  rw [walsh_split]
  simp [dot, sign, ZMod.card]

lemma coeff_bound {n : ℕ} (f : V n → Bool) (γ : V n) (hγ : γ ≠ 0) :
    |walsh f γ| ≤ 2 * ((support f).card : ℤ) := by
  rw [walsh_split, cancel_nonzero γ hγ, zero_sub, abs_neg, abs_mul]
  norm_num
  have h : |∑ x ∈ support f, sign (dot x γ)| ≤ (support f).card := by
    calc
      _ ≤ ∑ x ∈ support f, |sign (dot x γ)| := abs_sum_le_sum_abs _ _
      _ = _ := by simp [sign_abs]
  omega

lemma constant_dot {n : ℕ} (s : Finset (V n)) (hn : 0 < n) (hs : s.card ≤ n) :
    ∃ γ : V n, γ ≠ 0 ∧ ∃ b : ZMod 2, ∀ x ∈ s, dot x γ = b := by
  classical
  by_cases he : s.Nonempty
  · obtain ⟨a, ha⟩ := he
    let A := s.erase a
    let T : V n → (A → ZMod 2) := fun γ x => dot (x.val - a) γ
    have hc : A.card < n := by
      dsimp only [A]
      rw [card_erase_of_mem ha]
      have hp := card_pos.mpr (show s.Nonempty from ⟨a, ha⟩)
      omega
    have hni : ¬ Function.Injective T := by
      intro hi
      have h := Fintype.card_le_of_injective T hi
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ZMod.card] at h
      exact (not_le_of_gt (pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ)) hc)) h
    obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp hni
    refine ⟨x - y, sub_ne_zero.mpr hne, dot a (x - y), ?_⟩
    intro b hb
    by_cases hba : b = a
    · rw [hba]
    · have hmem : b ∈ A := mem_erase.mpr ⟨hba, hb⟩
      have h := congrFun hxy ⟨b, hmem⟩
      change dot (b - a) x = dot (b - a) y at h
      have h₀ : dot (b - a) (x - y) = 0 := by rw [dot_sub_right, h, sub_self]
      rw [dot_sub_left, sub_eq_zero] at h₀
      exact h₀
  · let j : Fin n := ⟨0, hn⟩
    let γ : V n := Pi.single j 1
    have hg : γ ≠ 0 := by
      intro h
      have hj := congrFun h j
      simp [γ] at hj
    exact ⟨γ, hg, 0, fun x hx => (he ⟨x, hx⟩).elim⟩

lemma coeff_attained {n : ℕ} (f : V n → Bool) (hn : 0 < n) (hs : (support f).card ≤ n) :
    ∃ γ : V n, γ ≠ 0 ∧ |walsh f γ| = 2 * ((support f).card : ℤ) := by
  obtain ⟨γ, hγ, b, hb⟩ := constant_dot (support f) hn hs
  refine ⟨γ, hγ, ?_⟩
  have hsum : (∑ x ∈ support f, sign (dot x γ)) = ((support f).card : ℤ) * sign b := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun x hx => congrArg sign (hb x hx)
  rw [walsh_split, cancel_nonzero γ hγ, zero_sub, abs_neg, hsum, abs_mul, abs_mul, sign_abs,
    abs_of_nonneg (Int.natCast_nonneg _)]
  norm_num

end OMA.X_mo_204519

open OMA.X_mo_204519

theorem OMA.solution : type_of% @OMA.S_mo_204519.main := by
  intro n f
  exact ⟨zero_coeff f, coeff_bound f, coeff_attained f⟩
