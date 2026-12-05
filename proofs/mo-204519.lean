import OMAStatements.S_mo_204519

open OMA.S_mo_204519

theorem OMA.solution : type_of% @OMA.S_mo_204519.main := by
  intro n f
  classical
  let S := Finset.univ.filter fun x => f x = true
  have expand (γ : Fin n → ZMod 2) :
      walsh f γ = (∑ x, sign (dot x γ)) - 2 * ∑ x ∈ S, sign (dot x γ) := by
    rw [Finset.mul_sum]
    simp only [S, Finset.sum_filter, walsh]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    cases f x <;> simp <;> ring
  have hzero : walsh f 0 = (2 : ℤ)^n - 2 * (S.card : ℤ) := by
    rw [expand]
    simp [dot, sign]
  have reduced (γ : Fin n → ZMod 2) (hγ : γ ≠ 0) :
      walsh f γ = - (2 * ∑ x ∈ S, sign (dot x γ)) := by
    have nonzero : ∃ j, γ j ≠ 0 := by
      by_contra! h
      exact hγ (funext h)
    obtain ⟨j, hj⟩ := nonzero
    have hj' : γ j = 1 := by
      generalize he : γ j = b at hj ⊢
      fin_cases b
      · exact (hj rfl).elim
      · rfl
    let y : Fin n → ZMod 2 := Pi.single j 1
    have hy : dot y γ = 1 := by
      rw [dot, Finset.sum_eq_single j]
      · simp [y, hj']
      · intro i _ hi
        simp [y, Pi.single_eq_of_ne hi]
      · simp
    have flip (x : Fin n → ZMod 2) : sign (dot (x + y) γ) = -sign (dot x γ) := by
      have hx : dot (x + y) γ = dot x γ + dot y γ := by
        simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      rw [hx, hy]
      generalize dot x γ = b
      fin_cases b <;> decide
    have hsum : ∑ x, sign (dot x γ) = 0 := by
      have he := Equiv.sum_comp (Equiv.addRight y) (fun x => sign (dot x γ))
      change (∑ x, sign (dot (x + y) γ)) = _ at he
      simp_rw [flip, Finset.sum_neg_distrib] at he
      omega
    rw [expand, hsum, zero_sub]
  refine ⟨hzero, ?_, ?_⟩
  · intro γ hγ
    have hbd : |∑ x ∈ S, sign (dot x γ)| ≤ (S.card : ℤ) := by
      calc
        _ ≤ ∑ x ∈ S, |sign (dot x γ)| := Finset.abs_sum_le_sum_abs _ _
        _ = _ := by simp [sign, apply_ite abs]
    rw [reduced γ hγ, abs_neg, abs_mul]
    norm_num
    omega
  · intro hn hs
    change S.card ≤ n at hs
    change ∃ γ ≠ 0, |walsh f γ| = 2 * (S.card : ℤ)
    by_cases hempty : S = ∅
    · let j : Fin n := ⟨0, hn⟩
      let γ : Fin n → ZMod 2 := Pi.single j 1
      have hγ : γ ≠ 0 := by
        intro h
        have hj := congrFun h j
        simp [γ] at hj
      exact ⟨γ, hγ, by rw [reduced γ hγ, hempty]; simp⟩
    obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    let T := S.erase x₀
    have hT : T.card < n := by
      have he : T.card = S.card - 1 := Finset.card_erase_of_mem hx₀
      have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty)
      omega
    let eval (γ : Fin n → ZMod 2) (x : T) := dot (x.val - x₀) γ
    have hnot : ¬ Function.Injective eval := by
      apply Fintype.not_injective_of_card_lt
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ZMod.card]
      exact Nat.pow_lt_pow_right (by decide) hT
    simp only [Function.Injective] at hnot
    push Not at hnot
    obtain ⟨u, v, huv, hne⟩ := hnot
    let γ := u - v
    have hγ : γ ≠ 0 := sub_ne_zero.mpr hne
    have hdot (x) (hx : x ∈ S) : dot x γ = dot x₀ γ := by
      by_cases heq : x = x₀
      · rw [heq]
      let a : T := ⟨x, Finset.mem_erase.mpr ⟨heq, hx⟩⟩
      have ha : dot (x - x₀) u = dot (x - x₀) v := congrFun huv a
      have hsub : dot (x - x₀) (u - v) = 0 := by
        simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        change dot (x - x₀) u - dot (x - x₀) v = 0
        rw [ha, sub_self]
      have he : dot (x - x₀) γ = dot x γ - dot x₀ γ := by
        simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mp (he.symm.trans hsub)
    have hsum : (∑ x ∈ S, sign (dot x γ)) = (S.card : ℤ) * sign (dot x₀ γ) := by
      rw [← nsmul_eq_mul]
      exact Finset.sum_eq_card_nsmul fun x hx => congrArg sign (hdot x hx)
    refine ⟨γ, hγ, ?_⟩
    rw [reduced γ hγ, hsum, abs_neg, abs_mul, abs_mul]
    simp [sign, apply_ite abs, abs_of_nonneg (Int.natCast_nonneg _)]
