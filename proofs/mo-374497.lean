import OMAStatements.S_mo_374497

open scoped Padic
open Function

namespace OMA.X_mo_374497

noncomputable def a (i : ℕ) : PadicAlgCl 3 := if i = 1 then 3 else if i = 3 then 1 else 0

noncomputable def f (x : PadicAlgCl 3) : PadicAlgCl 3 := 3 * x + x ^ 3

theorem norm3 : ‖(3 : PadicAlgCl 3)‖ = 3⁻¹ := by
  have h : (3 : PadicAlgCl 3) = algebraMap ℚ_[3] (PadicAlgCl 3) 3 := (map_ofNat _ 3).symm
  rw [h]
  rw [show algebraMap ℚ_[3] (PadicAlgCl 3) 3 = ((3 : ℚ_[3]) : PadicAlgCl 3) from rfl,
    PadicAlgCl.norm_extends]
  have := Padic.norm_p (p := 3)
  exact_mod_cast this

theorem norm2 : ‖(2 : PadicAlgCl 3)‖ = 1 := by
  have h : (2 : PadicAlgCl 3) = algebraMap ℚ_[3] (PadicAlgCl 3) 2 := (map_ofNat _ 2).symm
  rw [h]
  rw [show algebraMap ℚ_[3] (PadicAlgCl 3) 2 = ((2 : ℚ_[3]) : PadicAlgCl 3) from rfl,
    PadicAlgCl.norm_extends]
  have := (Padic.norm_natCast_eq_one_iff (p := 3) (n := 2)).mpr (by norm_num)
  exact_mod_cast this

theorem norm_a (i : ℕ) : ‖a i‖ ≤ 1 := by
  unfold a
  split_ifs
  · rw [norm3]; norm_num
  · simp
  · simp

theorem mem_a (i : ℕ) : a i ∈ (⊥ : IntermediateField ℚ_[3] (PadicAlgCl 3)) := by
  unfold a
  split_ifs
  · exact IntermediateField.mem_bot.mpr ⟨3, map_ofNat _ 3⟩
  · exact IntermediateField.mem_bot.mpr ⟨1, map_one _⟩
  · exact IntermediateField.mem_bot.mpr ⟨0, map_zero _⟩

theorem hasSum_a (x : PadicAlgCl 3) : HasSum (fun i => a i * x ^ i) (f x) := by
  have h : HasSum (fun i => a i * x ^ i) (∑ i ∈ ({1, 3} : Finset ℕ), a i * x ^ i) :=
    hasSum_sum_of_ne_finset_zero (by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [a, hi.1, hi.2])
  convert h using 1
  rw [Finset.sum_insert (by norm_num), Finset.sum_singleton]
  simp [a, f]

theorem prefixed_zero (y : PadicAlgCl 3) (hy : ‖y‖ < 1) (h : f y = y) : y = 0 := by
  by_contra hy0
  have h2 : y * (2 + y ^ 2) = 0 := by
    unfold f at h
    linear_combination h
  have h3 : y ^ 2 = -2 := by
    rcases mul_eq_zero.mp h2 with h4 | h4
    · exact absurd h4 hy0
    · linear_combination h4
  have h4 : ‖y‖ ^ 2 = 1 := by
    rw [← norm_pow, h3, norm_neg, norm2]
  have h5 : 0 ≤ ‖y‖ := norm_nonneg _
  nlinarith

end OMA.X_mo_374497

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_374497.main) := by
  intro h
  have key := h 3 ⊥ OMA.X_mo_374497.a OMA.X_mo_374497.f 1
    (fun i => ⟨OMA.X_mo_374497.mem_a i, OMA.X_mo_374497.norm_a i⟩)
    (by simp [OMA.X_mo_374497.a])
    ⟨1, by simp [OMA.X_mo_374497.a], by simp [OMA.X_mo_374497.a, OMA.X_mo_374497.norm3]; norm_num,
      fun j hj => by
        have : j = 0 := by omega
        subst this; simp [OMA.X_mo_374497.a]⟩
    (by simp [OMA.X_mo_374497.a])
    (by
      intro i hi
      have : i < 3 := by simpa using hi
      interval_cases i <;> simp [OMA.X_mo_374497.a, OMA.X_mo_374497.norm3] <;> norm_num)
    (fun x _ => OMA.X_mo_374497.hasSum_a x) 1 one_pos
  obtain ⟨e⟩ := key
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : PadicAlgCl 3) (by norm_num : 0 < 2)
  have hx0 : x ≠ 0 := by
    rintro rfl
    norm_num at hx
  have hxn : ‖x‖ < 1 := by
    have h1 : ‖x‖ ^ 2 = 3⁻¹ := by
      rw [← norm_pow, hx, norm_neg, OMA.X_mo_374497.norm3]
    have h2 : 0 ≤ ‖x‖ := norm_nonneg _
    nlinarith
  have hfx : ∀ z : PadicAlgCl 3, z ^ 2 = -3 → OMA.X_mo_374497.f z = 0 := by
    intro z hz
    unfold OMA.X_mo_374497.f
    linear_combination z * hz
  have m1 : x ∈ OMA.S_mo_374497.torsion 3 OMA.X_mo_374497.f 1 := by
    refine ⟨hxn, ?_, ?_⟩
    · simpa using hfx x hx
    · simpa using hx0
  have m2 : -x ∈ OMA.S_mo_374497.torsion 3 OMA.X_mo_374497.f 1 := by
    refine ⟨by rwa [norm_neg], ?_, ?_⟩
    · simpa using hfx (-x) (by rw [neg_sq]; exact hx)
    · simpa using hx0
  have hsub : ∀ u v : OMA.S_mo_374497.preFixed 3 OMA.X_mo_374497.f 1, u = v := by
    intro u v
    apply Subtype.ext
    have hu := u.2
    have hv := v.2
    simp only [OMA.S_mo_374497.preFixed, Set.mem_ofPred_eq, iterate_one, Nat.sub_self,
      iterate_zero, id_eq] at hu hv
    rw [OMA.X_mo_374497.prefixed_zero _ hu.1 hu.2, OMA.X_mo_374497.prefixed_zero _ hv.1 hv.2]
  have heq := e.injective (hsub (e ⟨x, m1⟩) (e ⟨-x, m2⟩))
  have hxx : x = -x := congrArg Subtype.val heq
  have : (2 : PadicAlgCl 3) * x = 0 := by linear_combination hxx
  rcases mul_eq_zero.mp this with h2 | h2
  · norm_num at h2
  · exact hx0 h2
