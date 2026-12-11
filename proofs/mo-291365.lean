import OMAStatements.S_mo_291365

open OMA.S_mo_291365
open Filter Topology
open scoped Topology

namespace OMA.S_mo_291365

private lemma energy_subgradient_deriv
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : ℝ) (J : X → X →L[ℝ] ℝ)
    (hsub : ∀ x y, energy p x + J x (y-x) ≤ energy p y)
    (hsmooth : ∀ x h : X, DifferentiableAt ℝ (fun t : ℝ => energy p (x + t • h)) 0)
    (x h : X) :
    HasDerivAt (fun t : ℝ => energy p (x + t • h)) (J x h) 0 := by
  let f : ℝ → ℝ := fun t => energy p (x + t • h)
  have hdiff : DifferentiableAt ℝ f 0 := hsmooth x h
  let L : ℝ := deriv f 0
  have hL : HasDerivAt f L 0 := hdiff.hasDerivAt
  have hineq : ∀ t : ℝ, energy p x + t * J x h ≤ energy p (x + t • h) := by
    intro t
    have h := hsub x (x + t • h)
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm, smul_eq_mul] using h
  have hright : Tendsto (fun t : ℝ => (f t - f 0) / t) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    simpa [f, div_eq_mul_inv, smul_eq_mul, mul_comm] using hL.tendsto_slope_zero_right
  have hleft : Tendsto (fun t : ℝ => (f t - f 0) / t) (𝓝[<] (0 : ℝ)) (𝓝 L) := by
    simpa [f, div_eq_mul_inv, smul_eq_mul, mul_comm] using hL.tendsto_slope_zero_left
  have hcleL : J x h ≤ L := by
    apply ge_of_tendsto hright
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    have h : f 0 + t * J x h ≤ f t := by simpa [f] using hineq t
    rw [le_div_iff₀ ht0]
    linarith
  have hLleC : L ≤ J x h := by
    apply le_of_tendsto hleft
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t < 0 := ht
    have h : f 0 + t * J x h ≤ f t := by simpa [f] using hineq t
    rw [div_le_iff_of_neg ht0]
    linarith
  have hLC : L = J x h := le_antisymm hLleC hcleL
  simpa [f, hLC] using hL

private lemma energy_ray_set_eq
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : ℝ) (J : X → X →L[ℝ] ℝ)
    (hsub : ∀ x y, energy p x + J x (y-x) ≤ energy p y)
    (hsmooth : ∀ x h : X, DifferentiableAt ℝ (fun t : ℝ => energy p (x + t • h)) 0)
    (h : X) (a : ℝ) :
    {x : X | ∃ t : ℝ, 0 < t ∧
      energy p (x + t • h) < energy p x + t * a} =
    {x : X | J x h < a} := by
  ext x
  constructor
  · rintro ⟨t, ht, hlt⟩
    have hsub' : energy p x + t * J x h ≤ energy p (x + t • h) := by
      have h := hsub x (x + t • h)
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm, smul_eq_mul] using h
    have hlt' : t * J x h < t * a := by linarith
    exact lt_of_mul_lt_mul_left hlt' ht.le
  · intro hx
    have hderiv := energy_subgradient_deriv p J hsub hsmooth x h
    have hright : Tendsto
        (fun t : ℝ => (energy p (x + t • h) - energy p x) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 (J x h)) := by
      simpa [div_eq_mul_inv, smul_eq_mul, mul_comm] using hderiv.tendsto_slope_zero_right
    have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (energy p (x + t • h) - energy p x) / t < a :=
      hright.eventually (isOpen_Iio.mem_nhds hx)
    obtain ⟨t, hslt, ht⟩ := (hlt.and self_mem_nhdsWithin).exists
    refine ⟨t, ht, ?_⟩
    have ht0 : 0 < t := ht
    have hlt' : energy p (x + t • h) - energy p x < a * t :=
      (div_lt_iff₀ ht0).mp hslt
    linarith

end OMA.S_mo_291365

theorem OMA.solution : type_of% @OMA.S_mo_291365.main := by
  intro X _ _ _ p _hp J hsub hsmooth
  constructor
  · intro hcont h a
    have hsetX := energy_ray_set_eq p J hsub hsmooth h a
    have hset : {w : WeakSpace ℝ X | ∃ t : ℝ, 0 < t ∧
        energy p ((toWeakSpace ℝ X).symm w + t • h) <
          energy p ((toWeakSpace ℝ X).symm w) + t * a} =
        {w : WeakSpace ℝ X | J ((toWeakSpace ℝ X).symm w) h < a} := by
      ext w
      have hw := congrArg (fun s : Set X => (toWeakSpace ℝ X).symm w ∈ s) hsetX
      simpa using hw
    rw [hset]
    exact (hcont h).isOpen_preimage (Set.Iio a) isOpen_Iio
  · intro hopen h
    rw [OrderTopology.continuous_iff]
    intro a
    constructor
    · have hsetX := energy_ray_set_eq p J hsub hsmooth (-h) (-a)
      have hset : {w : WeakSpace ℝ X | ∃ t : ℝ, 0 < t ∧
          energy p ((toWeakSpace ℝ X).symm w + t • (-h)) <
            energy p ((toWeakSpace ℝ X).symm w) + t * (-a)} =
          {w : WeakSpace ℝ X | a < J ((toWeakSpace ℝ X).symm w) h} := by
        ext w
        have hw := congrArg (fun s : Set X => (toWeakSpace ℝ X).symm w ∈ s) hsetX
        simpa using hw
      change IsOpen {w : WeakSpace ℝ X | a < J ((toWeakSpace ℝ X).symm w) h}
      rw [← hset]
      exact hopen (-h) (-a)
    · have hsetX := energy_ray_set_eq p J hsub hsmooth h a
      have hset : {w : WeakSpace ℝ X | ∃ t : ℝ, 0 < t ∧
          energy p ((toWeakSpace ℝ X).symm w + t • h) <
            energy p ((toWeakSpace ℝ X).symm w) + t * a} =
          {w : WeakSpace ℝ X | J ((toWeakSpace ℝ X).symm w) h < a} := by
        ext w
        have hw := congrArg (fun s : Set X => (toWeakSpace ℝ X).symm w ∈ s) hsetX
        simpa using hw
      change IsOpen {w : WeakSpace ℝ X | J ((toWeakSpace ℝ X).symm w) h < a}
      rw [← hset]
      exact hopen h a
