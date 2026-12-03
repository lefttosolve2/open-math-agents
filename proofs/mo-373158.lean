import OMAStatements.S_mo_373158
import Mathlib

theorem OMA.W231.intJac : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases h : P = ⊥
  · subst h
    refine le_antisymm (fun x hx => ?_) bot_le
    rw [Ideal.mem_jacobson_bot] at hx
    have h1 := hx 2
    have h2 := hx 3
    rw [Int.isUnit_iff] at h1 h2
    simp only [Ideal.mem_bot]
    omega
  · have := hP.isMaximal h
    exact Ideal.jacobson_eq_self_of_isMaximal

theorem OMA.W231.main373 : ∀ (K : Type) [Field K], Group.FG Kˣ → Finite K := by
  intro K _ hfg
  obtain ⟨S, hS, hSf⟩ := Group.fg_iff.mp hfg
  set T : Set K := (fun u : Kˣ => (u : K)) '' S ∪ (fun u : Kˣ => ((u⁻¹ : Kˣ) : K)) '' S with hT
  have hTf : T.Finite := (hSf.image _).union (hSf.image _)
  have hadj : Algebra.adjoin ℤ T = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx : x = 0
    · rw [hx]; exact Subalgebra.zero_mem _
    have hmem : Units.mk0 x hx ∈ Subgroup.closure S := by rw [hS]; trivial
    have key : ∀ u : Kˣ, u ∈ Subgroup.closure S →
        (u : K) ∈ Algebra.adjoin ℤ T ∧ ((u⁻¹ : Kˣ) : K) ∈ Algebra.adjoin ℤ T := by
      intro u hu
      induction hu using Subgroup.closure_induction with
      | mem v hv =>
        exact ⟨Algebra.subset_adjoin (Or.inl ⟨v, hv, rfl⟩),
          Algebra.subset_adjoin (Or.inr ⟨v, hv, rfl⟩)⟩
      | one => simp
      | mul a b _ _ ha hb =>
        constructor
        · rw [Units.val_mul]; exact Subalgebra.mul_mem _ ha.1 hb.1
        · rw [mul_inv_rev, Units.val_mul]; exact Subalgebra.mul_mem _ hb.2 ha.2
      | inv a _ ha => exact ⟨ha.2, by rw [inv_inv]; exact ha.1⟩
    have := (key _ hmem).1
    simpa using this
  have : Algebra.FiniteType ℤ K := ⟨⟨hTf.toFinset, by rw [Set.Finite.coe_toFinset, hadj]⟩⟩
  have : IsJacobsonRing ℤ := OMA.W231.intJac
  have : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
  have : Algebra.IsIntegral ℤ K := Algebra.IsIntegral.of_finite ℤ K
  have hmax : (Ideal.comap (algebraMap ℤ K) (⊥ : Ideal K)).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (⊥ : Ideal K)
  have hne : Ideal.comap (algebraMap ℤ K) (⊥ : Ideal K) ≠ ⊥ := by
    intro h
    rw [h] at hmax
    have := hmax.ne_top
    have hu : ¬ IsUnit (2 : ℤ) := by rw [Int.isUnit_iff]; omega
    have h2 : (Ideal.span {(2 : ℤ)}) ≠ ⊤ := by
      rwa [Ne, Ideal.span_singleton_eq_top]
    have := hmax.eq_of_le h2 bot_le
    have h2m : (2 : ℤ) ∈ Ideal.span {(2 : ℤ)} := Ideal.mem_span_singleton_self 2
    rw [← this] at h2m
    simp at h2m
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  rw [Ideal.mem_comap, Ideal.mem_bot, algebraMap_int_eq, eq_intCast] at hn
  have hp : ringChar K ≠ 0 := by
    intro h0
    have := (CharP.intCast_eq_zero_iff K (ringChar K) n).mp hn
    rw [h0, Nat.cast_zero, zero_dvd_iff] at this
    exact hn0 this
  have : NeZero (ringChar K) := ⟨hp⟩
  let _ : Algebra (ZMod (ringChar K)) K := ZMod.algebra K (ringChar K)
  have : Module.Finite (ZMod (ringChar K)) K := Module.Finite.of_restrictScalars_finite ℤ _ K
  exact Module.finite_of_finite (ZMod (ringChar K))

theorem OMA.solution : type_of% @OMA.S_mo_373158.main := OMA.W231.main373
