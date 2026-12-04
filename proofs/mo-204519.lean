import OMAStatements.S_mo_204519

namespace OMA.P_mo_204519

open OMA.S_mo_204519
open scoped BigOperators

theorem solution : type_of% @OMA.S_mo_204519.main := by
  intro n f
  dsimp only
  let S : Finset (Fin n → ZMod 2) := Finset.univ.filter fun x => f x = true
  have hdot0 : ∀ x : Fin n → ZMod 2, dot x 0 = 0 := fun x => by simp [dot]
  have hsign0 : sign 0 = 1 := rfl
  have hsign1 : sign 1 = -1 := by decide
  have hsign_add : ∀ a b : ZMod 2, sign (a + b) = sign a * sign b := by decide
  have hdot_add : ∀ x y γ : Fin n → ZMod 2, dot (x + y) γ = dot x γ + dot y γ := by
    intro x y γ
    simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  -- Character orthogonality: for γ ≠ 0, ∑ x, sign (dot x γ) = 0!
  have horth : ∀ γ : Fin n → ZMod 2, γ ≠ 0 → (∑ x : Fin n → ZMod 2, sign (dot x γ)) = 0 := by
    intro γ hγ
    have hex : ∃ i : Fin n, γ i ≠ 0 := by
      by_contra hall; push Not at hall; exact hγ (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hγi : γ i = 1 := by
      have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      exact (hcases (γ i)).resolve_left hi
    let e : Fin n → ZMod 2 := Pi.single i 1
    have hdot_e : dot e γ = 1 := by
      rw [dot, Finset.sum_eq_single i]
      · simp [e, hγi]
      · intro j _ hji
        simp [e, Pi.single_eq_of_ne hji]
      · intro h
        exact (h (Finset.mem_univ i)).elim
    have hsum_shift : (∑ x : Fin n → ZMod 2, sign (dot (x + e) γ)) =
        ∑ x : Fin n → ZMod 2, sign (dot x γ) :=
      Equiv.sum_comp (Equiv.addRight e) (fun x => sign (dot x γ))
    have hneg : (∑ x : Fin n → ZMod 2, sign (dot (x + e) γ)) =
        - ∑ x : Fin n → ZMod 2, sign (dot x γ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hdot_add, hdot_e, hsign_add, hsign1]
      ring
    linarith
  -- Walsh formula for nonzero γ: walsh f γ = -2 * ∑ x ∈ S, sign (dot x γ)!
  have hwalsh_ne : ∀ γ : Fin n → ZMod 2, γ ≠ 0 →
      walsh f γ = -2 * ∑ x ∈ S, sign (dot x γ) := by
    intro γ hγ
    have hterm : ∀ x : Fin n → ZMod 2,
        (if f x then (-1 : ℤ) else 1) * sign (dot x γ) =
        sign (dot x γ) - 2 * (if f x = true then sign (dot x γ) else 0) := by
      intro x
      cases f x
      · simp
      · simp; ring
    unfold walsh
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, horth γ hγ, zero_sub, ← Finset.mul_sum, Finset.sum_filter]
    ring
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: walsh f 0 = 2^n - 2 * S.card
    unfold walsh
    have hterm : ∀ x : Fin n → ZMod 2,
        (if f x then (-1 : ℤ) else 1) * sign (dot x 0) =
        1 - 2 * (if f x = true then (1 : ℤ) else 0) := by
      intro x
      rw [hdot0, hsign0, mul_one]
      cases f x <;> simp
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card, nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole]
    push_cast
    rfl
  · -- Part 2: |walsh f γ| ≤ 2 * S.card for γ ≠ 0
    intro γ hγ
    rw [hwalsh_ne γ hγ, abs_mul, show |(-2 : ℤ)| = 2 by decide]
    have hsum_le : |∑ x ∈ S, sign (dot x γ)| ≤ (S.card : ℤ) := by
      calc |∑ x ∈ S, sign (dot x γ)|
          ≤ ∑ x ∈ S, |sign (dot x γ)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ _x ∈ S, (1 : ℤ) := Finset.sum_congr rfl fun x _ => by
            dsimp only [sign]; split_ifs <;> decide
        _ = (S.card : ℤ) := by simp
    linarith
  · -- Part 3: 0 < n → S.card ≤ n → ∃ γ ≠ 0, |walsh f γ| = 2 * S.card
    intro hn hSn
    by_cases hS0 : S = ∅
    · let γ : Fin n → ZMod 2 := Pi.single ⟨0, hn⟩ 1
      have hγ : γ ≠ 0 := by
        intro h0
        have := congrFun h0 ⟨0, hn⟩
        simp [γ] at this
      refine ⟨γ, hγ, ?_⟩
      change |walsh f γ| = 2 * (S.card : ℤ)
      rw [hwalsh_ne γ hγ, hS0]
      simp
    · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
      let T : Finset (Fin n → ZMod 2) := S.erase x₀
      have hT_card : T.card < n := by
        rw [Finset.card_erase_of_mem hx₀]
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨x₀, hx₀⟩
        have hSn' : S.card ≤ n := hSn
        omega
      -- Linear map L : (Fin n → ZMod 2) →ₗ[ZMod 2] (T → ZMod 2) sending γ ↦ (fun x => dot (x - x₀) γ)!
      let L : (Fin n → ZMod 2) →ₗ[ZMod 2] (T → ZMod 2) :=
        { toFun := fun γ x => dot (x.1 - x₀) γ
          map_add' := fun γ₁ γ₂ => by
            ext x; simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c γ => by
            ext x; simp only [dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring }
      have hrank : Module.finrank (ZMod 2) (T → ZMod 2) <
          Module.finrank (ZMod 2) (Fin n → ZMod 2) := by
        rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_fin]
        exact hT_card
      have hker_ne : LinearMap.ker L ≠ ⊥ := by
        intro hbot
        have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
        have hle := LinearMap.finrank_le_finrank_of_injective hinj
        omega
      obtain ⟨γ, hγ_ker, hγ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      refine ⟨γ, hγ_ne, ?_⟩
      have hconst : ∀ x ∈ S, dot x γ = dot x₀ γ := by
        intro x hx
        by_cases hxx : x = x₀
        · rw [hxx]
        · have hxT : x ∈ T := Finset.mem_erase.mpr ⟨hxx, hx⟩
          have h0 : L γ ⟨x, hxT⟩ = 0 := congrFun (LinearMap.mem_ker.mp hγ_ker) ⟨x, hxT⟩
          change dot (x - x₀) γ = 0 at h0
          have hsub : dot (x - x₀) γ = dot x γ - dot x₀ γ := by
            simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
          rw [hsub, sub_eq_zero] at h0
          exact h0
      rw [hwalsh_ne γ hγ_ne]
      have hsum_eq : ∑ x ∈ S, sign (dot x γ) = (S.card : ℤ) * sign (dot x₀ γ) := by
        calc ∑ x ∈ S, sign (dot x γ)
            = ∑ _x ∈ S, sign (dot x₀ γ) := Finset.sum_congr rfl fun x hx => by rw [hconst x hx]
          _ = (S.card : ℤ) * sign (dot x₀ γ) := by simp
      rw [hsum_eq, abs_mul, abs_mul, show |(-2 : ℤ)| = 2 by decide,
        show |sign (dot x₀ γ)| = 1 by dsimp only [sign]; split_ifs <;> decide,
        abs_of_nonneg (Nat.cast_nonneg _), mul_one]

end OMA.P_mo_204519

theorem OMA.solution : type_of% @OMA.S_mo_204519.main :=
  OMA.P_mo_204519.solution
