import OMAStatements.S_arxiv_1901_03555
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_03555.main := by

  intro F R V _ _ _ _ _ _ B ρ hρ hreg _ hadjR r hloc
  have pair_zero : ∀ x : V, B.pair x 0 = 0 := by
    intro x
    have h := B.add_right x 0 0
    simpa using h
  have key : ∀ t : R, Function.Injective (ρ t) → ∀ q : R, t * q * t = t → q * t = 1 := by
    intro t ht q hq
    have h0 : t * (1 - q * t) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, hq, sub_self]
    have h1 : ρ (1 - q * t) = 0 := by
      apply LinearMap.ext
      intro x
      apply ht
      have h2 : ρ (t * (1 - q * t)) x = 0 := by
        rw [h0, map_zero, LinearMap.zero_apply]
      rw [map_mul] at h2
      have h2' : ρ t (ρ (1 - q * t) x) = 0 := h2
      rw [h2']
      simp
    have h3 : 1 - q * t = 0 := hρ (by rw [h1, map_zero])
    exact (sub_eq_zero.mp h3).symm
  have inj1 : Function.Injective (ρ r) := by
    refine (injective_iff_map_eq_zero (ρ r)).mpr fun x hx => ?_
    have hfin : Module.Finite F (Submodule.span F ({x} : Set V)) :=
      Module.Finite.span_of_finite F (Set.finite_singleton x)
    obtain ⟨W, hUW, _, α, αadj, _, hag⟩ := hloc _ hfin
    have hxU : x ∈ Submodule.span F ({x} : Set V) := Submodule.subset_span rfl
    have h1 : ((α ⟨x, hUW hxU⟩ : W) : V) = ρ r x := (hag ⟨x, hxU⟩).1
    have h2 : α ⟨x, hUW hxU⟩ = 0 := by
      apply Subtype.ext
      exact h1.trans hx
    have h3 : (⟨x, hUW hxU⟩ : W) = 0 := by
      apply α.injective
      rw [h2, map_zero]
    exact congrArg Subtype.val h3
  have inj2 : Function.Injective (ρ (star r)) := by
    refine (injective_iff_map_eq_zero (ρ (star r))).mpr fun y hy => ?_
    apply B.nondegenerate
    intro z
    have hfin : Module.Finite F (Submodule.span F ({y, z} : Set V)) :=
      Module.Finite.span_of_finite F ((Set.finite_singleton z).insert y)
    obtain ⟨W, hUW, _, α, αadj, hadj, hag⟩ := hloc _ hfin
    have hyU : y ∈ Submodule.span F ({y, z} : Set V) := Submodule.subset_span (by simp)
    have hzU : z ∈ Submodule.span F ({y, z} : Set V) := Submodule.subset_span (by simp)
    have h1 : ((αadj ⟨y, hUW hyU⟩ : W) : V) = ρ (star r) y := (hag ⟨y, hyU⟩).2
    obtain ⟨u, hu⟩ := α.surjective ⟨z, hUW hzU⟩
    have h2 := hadj u ⟨y, hUW hyU⟩
    rw [hu, h1, hy, pair_zero] at h2
    exact h2
  obtain ⟨s, hs⟩ := hreg r
  obtain ⟨s', hs'⟩ := hreg (star r)
  have h1 : s * r = 1 := key r inj1 s hs
  have h2 : s' * star r = 1 := key (star r) inj2 s' hs'
  have h3 : r * star s' = 1 := by
    have := congrArg star h2
    simpa using this
  have h4 : s = star s' := by
    calc s = s * (r * star s') := by rw [h3, mul_one]
      _ = (s * r) * star s' := by rw [mul_assoc]
      _ = star s' := by rw [h1, one_mul]
  exact ⟨⟨r, s, by rw [h4]; exact h3, h1⟩, rfl⟩
