import OMAStatements.S_mo_204519

-- Problem: Largest Fourier coefficient of sparse boolean function
-- Upstream: formal-conjectures statements/mo-204519.lean:0 (declaration OMA.S_mo_204519.main)
-- Credit: @kub-inst (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Proof_mo_204519

open OMA.S_mo_204519
open scoped BigOperators

lemma sign_add (a b : ZMod 2) : sign (a + b) = sign a * sign b := by
  fin_cases a <;> fin_cases b <;> decide

lemma abs_sign (b : ZMod 2) : |sign b| = 1 := by
  fin_cases b <;> decide

lemma dot_add_left {n : ℕ} (x y γ : Fin n → ZMod 2) :
    dot (x + y) γ = dot x γ + dot y γ := by
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma dot_sub_left {n : ℕ} (x y γ : Fin n → ZMod 2) :
    dot (x - y) γ = dot x γ - dot y γ := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]

lemma dot_sub_right {n : ℕ} (x γ₁ γ₂ : Fin n → ZMod 2) :
    dot x (γ₁ - γ₂) = dot x γ₁ - dot x γ₂ := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

lemma sum_sign_dot_eq_zero {n : ℕ} {γ : Fin n → ZMod 2} (hγ : γ ≠ 0) :
    ∑ x : Fin n → ZMod 2, sign (dot x γ) = 0 := by
  have hex : ∃ i : Fin n, γ i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hγ (funext h)
  rcases hex with ⟨i, hi⟩
  have hi1 : γ i = 1 := by
    generalize h : γ i = v at hi ⊢
    fin_cases v
    · exact False.elim (hi rfl)
    · rfl
  let e : Fin n → ZMod 2 := Pi.single i 1
  have hdot_e : dot e γ = 1 := by
    simp [dot, e, Pi.single_apply, hi1]
  have hsum : ∑ x : Fin n → ZMod 2, sign (dot (e + x) γ) =
      ∑ x : Fin n → ZMod 2, sign (dot x γ) :=
    Equiv.sum_comp (Equiv.addLeft e) (fun x => sign (dot x γ))
  have hneg : ∀ x : Fin n → ZMod 2, sign (dot (e + x) γ) = -sign (dot x γ) := by
    intro x
    rw [dot_add_left, hdot_e, sign_add]
    have hs1 : sign 1 = -1 := by decide
    rw [hs1]
    ring
  simp_rw [hneg, Finset.sum_neg_distrib] at hsum
  linarith

lemma walsh_eq {n : ℕ} (f : (Fin n → ZMod 2) → Bool) (γ : Fin n → ZMod 2) :
    walsh f γ =
      (∑ x : Fin n → ZMod 2, sign (dot x γ)) -
        2 * ∑ x ∈ Finset.univ.filter (fun x => f x = true), sign (dot x γ) := by
  unfold walsh
  have hterm : ∀ x : Fin n → ZMod 2,
      (if f x then (-1 : ℤ) else 1) * sign (dot x γ) =
        sign (dot x γ) - (if f x = true then 2 * sign (dot x γ) else 0) := by
    intro x
    cases f x <;> simp <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.mul_sum]

end OMA.Proof_mo_204519

theorem OMA.solution : type_of% @OMA.S_mo_204519.main := by
  intro n f
  open OMA.S_mo_204519 OMA.Proof_mo_204519 in
  let S : Finset (Fin n → ZMod 2) := Finset.univ.filter (fun x => f x = true)
  refine ⟨?_, ?_, ?_⟩
  · rw [walsh_eq]
    have h0 : ∀ x : Fin n → ZMod 2, sign (dot x 0) = 1 := by
      intro x
      simp [dot, sign]
    simp_rw [h0, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
             ZMod.card, nsmul_eq_mul, mul_one]
    push_cast
    rfl
  · intro γ hγ
    rw [walsh_eq, sum_sign_dot_eq_zero hγ, zero_sub, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
    have hle : |∑ x ∈ S, sign (dot x γ)| ≤ ∑ x ∈ S, |sign (dot x γ)| :=
      Finset.abs_sum_le_sum_abs _ _
    simp_rw [abs_sign, Finset.sum_const, nsmul_eq_mul, mul_one] at hle
    linarith
  · intro hn hs
    by_cases hS : S = ∅
    · let e0 : Fin n → ZMod 2 := Pi.single (M := fun _ : Fin n => ZMod 2) ⟨0, hn⟩ (1 : ZMod 2)
      have he0 : e0 ≠ 0 := by
        intro h0
        have h1 : e0 ⟨0, hn⟩ = 0 := by rw [h0]; rfl
        simp [e0] at h1
      refine ⟨e0, he0, ?_⟩
      rw [walsh_eq, sum_sign_dot_eq_zero he0]
      simp [S, hS]
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
      rcases hne with ⟨x₀, hx₀⟩
      let S' : Finset (Fin n → ZMod 2) := S.erase x₀
      have hcardS' : S'.card < n := by
        have h1 : S'.card = S.card - 1 := Finset.card_erase_of_mem hx₀
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨x₀, hx₀⟩
        change S.card ≤ n at hs
        omega
      let L : (Fin n → ZMod 2) → (S' → ZMod 2) := fun γ x => dot (x.val - x₀) γ
      have hlt : Fintype.card (S' → ZMod 2) < Fintype.card (Fin n → ZMod 2) := by
        simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, ZMod.card]
        exact Nat.pow_lt_pow_right (by norm_num) hcardS'
      rcases Fintype.exists_ne_map_eq_of_card_lt L hlt with ⟨γ₁, γ₂, hγne, hLeq⟩
      refine ⟨γ₁ - γ₂, sub_ne_zero.mpr hγne, ?_⟩
      have hconst : ∀ x ∈ S, dot x (γ₁ - γ₂) = dot x₀ (γ₁ - γ₂) := by
        intro x hx
        by_cases hxx₀ : x = x₀
        · rw [hxx₀]
        · have hx' : x ∈ S' := Finset.mem_erase.mpr ⟨hxx₀, hx⟩
          have h1 : L γ₁ ⟨x, hx'⟩ = L γ₂ ⟨x, hx'⟩ := congrFun hLeq ⟨x, hx'⟩
          have h2 : dot (x - x₀) (γ₁ - γ₂) = 0 := by
            rw [dot_sub_right]
            exact sub_eq_zero.mpr h1
          rw [dot_sub_left] at h2
          exact sub_eq_zero.mp h2
      rw [walsh_eq, sum_sign_dot_eq_zero (sub_ne_zero.mpr hγne), zero_sub, abs_neg, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
      have hsum : ∑ x ∈ S, sign (dot x (γ₁ - γ₂)) = (S.card : ℤ) * sign (dot x₀ (γ₁ - γ₂)) := by
        rw [Finset.sum_congr rfl (fun x hx => by rw [hconst x hx]), Finset.sum_const, nsmul_eq_mul]
      rw [hsum, abs_mul, abs_sign, mul_one, abs_of_nonneg (Nat.cast_nonneg _)]
