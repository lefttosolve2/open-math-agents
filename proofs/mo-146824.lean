import OMAStatements.S_mo_146824
import Mathlib

/-!
If the form is nonnegative, every point of P satisfies ‖p.2‖ ≤ ‖p.1‖, so the first projection
P → E is injective, hence bijective by the dimension hypothesis; A is the second projection
composed with its inverse. Conversely, a contraction A whose graph is P makes the form
nonnegative pointwise.
-/

theorem OMA.solution : type_of% @OMA.S_mo_146824.main := by
  intro E F _ _ _ _ _ _ P hdim N hbar hdesc
  constructor
  · intro hpos
    have hle : ∀ p : P, ‖(p : E × F).2‖ ≤ ‖(p : E × F).1‖ := by
      intro p
      have h := hpos (N.mkQ p)
      rw [hdesc p] at h
      exact le_of_sq_le_sq (by linarith) (norm_nonneg _)
    let π : P →ₗ[ℂ] E := (LinearMap.fst ℂ E F).comp P.subtype
    have hinj : Function.Injective π := by
      refine (injective_iff_map_eq_zero π).mpr ?_
      intro p hp
      have h1 : (p : E × F).1 = 0 := hp
      have h2 : (p : E × F).2 = 0 := by
        have := hle p
        rw [h1, norm_zero] at this
        exact norm_le_zero_iff.mp this
      exact Subtype.ext (Prod.ext h1 h2)
    have hsurj : Function.Surjective π :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
    let e : P ≃ₗ[ℂ] E := LinearEquiv.ofBijective π ⟨hinj, hsurj⟩
    have he : ∀ x, ((e.symm x : P) : E × F).1 = x := fun x => e.apply_symm_apply x
    refine ⟨((LinearMap.snd ℂ E F).comp P.subtype).comp e.symm.toLinearMap, fun x => ?_,
      fun x y => ?_⟩
    · have := hle (e.symm x)
      rw [he] at this
      exact this
    · constructor
      · intro h
        have hp : e.symm x = ⟨(x, y), h⟩ := by
          rw [LinearEquiv.symm_apply_eq]
          rfl
        show y = ((e.symm x : P) : E × F).2
        rw [hp]
      · intro hy
        have : (x, y) = ((e.symm x : P) : E × F) := Prod.ext (he x).symm hy
        rw [this]
        exact (e.symm x).2
  · rintro ⟨A, hA, hP⟩ z
    obtain ⟨p, rfl⟩ := N.mkQ_surjective z
    rw [hdesc]
    have h := (hP (p : E × F).1 (p : E × F).2).mp p.2
    rw [h]
    have := pow_le_pow_left₀ (norm_nonneg _) (hA (p : E × F).1) 2
    linarith
