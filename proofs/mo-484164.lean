import OMAStatements.S_mo_484164

namespace OMA.X_mo_484164

open OMA.S_mo_484164

private theorem eval_single {K : Type} [Field K] (u : Kˣ × Kˣ) (v : ℤ × ℤ) (c : K) :
    evaluate u (AddMonoidAlgebra.single v c) = c * (u.1 : K)^v.1 * (u.2 : K)^v.2 := by
  simp [evaluate, AddMonoidAlgebra.lift_single, smul_eq_mul, mul_assoc]

private theorem point_injective {K : Type} [Field K] :
    Function.Injective (point : Kˣ × Kˣ → Ideal (Laurent K)) := by
  intro u v h
  have coord (k : ℤ × ℤ) (c : K)
      (hc : evaluate u (AddMonoidAlgebra.single k 1) = c) :
      evaluate v (AddMonoidAlgebra.single k 1) = c := by
    have hm : AddMonoidAlgebra.single k (1 : K) - algebraMap K (Laurent K) c ∈ point u := by
      change evaluate u _ = 0
      simp [hc, eval_single]
    rw [h] at hm
    change evaluate v _ = 0 at hm
    simpa [sub_eq_zero, eval_single] using hm
  apply Prod.ext
  · apply Units.ext
    have h₁ := coord (1, 0) (u.1 : K) (by simp [eval_single])
    simpa [eval_single] using h₁.symm
  · apply Units.ext
    have h₂ := coord (0, 1) (u.2 : K) (by simp [eval_single])
    simpa [eval_single] using h₂.symm

private noncomputable def a : ℂˣ × ℂˣ :=
  (Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num))

private theorem independent (m n : ℤ)
    (h : (a.1 : ℂ)^m * (a.2 : ℂ)^n = 1) : m = 0 ∧ n = 0 := by
  have hr : (2 : ℚ)^m * (3 : ℚ)^n = 1 := by
    apply (algebraMap ℚ ℂ).injective
    simpa [a, map_mul, map_zpow] using h
  have h22 : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide : 1 < 2)
  have h23 : padicValRat 2 (3 : ℚ) = 0 := by
    change padicValRat 2 ((3 : ℕ) : ℚ) = 0
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
    rfl
  have h32 : padicValRat 3 (2 : ℚ) = 0 := by
    change padicValRat 3 ((2 : ℕ) : ℚ) = 0
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)]
    rfl
  have h33 : padicValRat 3 (3 : ℚ) = 1 := padicValRat.self (by decide : 1 < 3)
  have hm := congrArg (padicValRat 2) hr
  have hn := congrArg (padicValRat 3) hr
  have h2 : (2 : ℚ)^m ≠ 0 := zpow_ne_zero _ (by norm_num)
  have h3 : (3 : ℚ)^n ≠ 0 := zpow_ne_zero _ (by norm_num)
  rw [padicValRat.mul h2 h3] at hm hn
  exact ⟨by simpa [h22, h23] using hm, by simpa [h32, h33] using hn⟩

private noncomputable def f : Laurent ℂ :=
  AddMonoidAlgebra.single (1, 0) 1 - AddMonoidAlgebra.single (0, 0) 1

private noncomputable def g : Laurent ℂ :=
  AddMonoidAlgebra.single (0, 1) 1 - AddMonoidAlgebra.single (0, 0) 1

private theorem support_two (k : ℤ × ℤ) (hk : k ≠ (0, 0)) :
    1 < (AddMonoidAlgebra.single k (1 : ℂ) -
      AddMonoidAlgebra.single (0, 0) (1 : ℂ)).coeff.support.card := by
  classical
  have hs : ({k, (0, 0)} : Finset (ℤ × ℤ)) ⊆
      (AddMonoidAlgebra.single k (1 : ℂ) - AddMonoidAlgebra.single (0, 0) 1).coeff.support := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;>
      simp [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_sub,
        AddMonoidAlgebra.coeff_single, hk, Ne.symm hk]
  have hc := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem (by simpa using hk), Finset.card_singleton] at hc
  omega

private noncomputable def u (k : ℤ) : ℂˣ × ℂˣ := (1, a.2 ^ k)

private theorem orbit_injective : Function.Injective (fun k : ℤ => orbit a (u k)) := by
  intro k l h
  change orbit a (u k) = orbit a (u l) at h
  have hm : point (u k) ∈ orbit a (u l) := by
    rw [← h]
    exact ⟨0, by simp⟩
  obtain ⟨m, hp⟩ := hm
  have he := point_injective hp
  have hfst := congrArg (fun v : ℂˣ × ℂˣ => (v.1 : ℂ)) he
  have hm0 : m = 0 := (independent m 0 (by simpa [u] using hfst)).1
  subst m
  have hsnd : (a.2 : ℂ)^l = (a.2 : ℂ)^k := by
    have h := congrArg (fun v : ℂˣ × ℂˣ => (v.2 : ℂ)) he
    simpa [u] using h
  have hx : (a.1 : ℂ)^(0 : ℤ) * (a.2 : ℂ)^(l-k) = 1 := by
    rw [zpow_zero, zpow_sub₀ a.2.ne_zero, one_mul, hsnd, div_self (zpow_ne_zero _ a.2.ne_zero)]
  have := (independent 0 (l-k) hx).2
  omega

private theorem maximal_point {K : Type} [Field K] (v : Kˣ × Kˣ) :
    (point v).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (evaluate v).toRingHom fun c =>
    ⟨algebraMap K (Laurent K) c, by simp [eval_single]⟩

private theorem occurring (k : ℤ) :
    (∀ P ∈ orbit a (u k), Ideal.IsMaximal P) ∧
      ∃ v, orbit a (u k) = orbit a v ∧
        (∃ P ∈ orbit a (u k), f ∈ P) ∧ (∃ Q ∈ orbit a (u k), g ∈ Q) := by
  refine ⟨?_, u k, rfl, ?_, ?_⟩
  · rintro _ ⟨m, rfl⟩
    exact maximal_point _
  · refine ⟨point (u k), ⟨0, by simp⟩, ?_⟩
    change evaluate (u k) f = 0
    simp [f, eval_single, u]
  · refine ⟨point (a ^ (-k) * u k), ⟨-k, rfl⟩, ?_⟩
    change evaluate (a ^ (-k) * u k) g = 0
    simp [g, eval_single, u]

theorem solve : type_of% @OMA.S_mo_484164.main := by
  constructor
  · intro K _ _ u v
    suffices ∀ u v : Kˣ × Kˣ, fullOrbit u ⊆ fullOrbit v by
      exact Set.Subset.antisymm (this u v) (this v u)
    intro t w Q hQ
    obtain ⟨b, hb⟩ := hQ
    exact ⟨b * t * w⁻¹, by simpa [mul_assoc] using hb⟩
  · intro h
    have hfin := h ℂ a independent f g (support_two (1, 0) (by decide))
      (support_two (0, 1) (by decide))
    apply (Set.infinite_range_of_injective orbit_injective)
    exact hfin.subset (by rintro _ ⟨k, rfl⟩; exact occurring k)

end OMA.X_mo_484164

theorem OMA.solution : type_of% @OMA.S_mo_484164.main :=
  OMA.X_mo_484164.solve
