import OMAStatements.S_mo_124968
import Mathlib

namespace OMA.P272

open OMA.S_mo_124968

theorem interior_mem {n d : ℕ} {ι : Type} [Finite ι] (F : ι → (Poly n d →ₗ[ℚ] ℚ))
    (hF : ∀ i, Continuous (F i)) (q0 : Poly n d) (hq0 : ∀ i, 0 < F i q0) :
    (interior (nef n d (Set.range F))).Nonempty := by
  refine ⟨q0, mem_interior_iff_mem_nhds.2 ?_⟩
  have : ∀ᶠ q in nhds q0, ∀ i, 0 < F i q := by
    rw [Filter.eventually_all]
    intro i
    exact continuousAt_const.eventually_lt (hF i).continuousAt (hq0 i)
  filter_upwards [this] with q hq
  rintro φ ⟨i, rfl⟩
  exact (hq i).le

theorem key {n d : ℕ} (p : Poly n d) (hp : p ∈ nonnegative n d) (a : Exponent n d)
    (ha : p a ≠ 0) :
    ∃ Φ : Set (Poly n d →ₗ[ℚ] ℚ), Φ.Finite ∧
      (interior (nef n d Φ)).Nonempty ∧ p ∈ nef n d Φ ∧ nef n d Φ ⊆ nonnegative n d := by
  classical
  let F : Option {b : Exponent n d // b ≠ a} → (Poly n d →ₗ[ℚ] ℚ) := fun o =>
    match o with
    | none => (p a)⁻¹ • LinearMap.proj a
    | some b => LinearMap.proj b.1 - (p b.1 / p a) • LinearMap.proj a
  have hFn : ∀ q, F none q = (p a)⁻¹ * q a := fun q => rfl
  have hFs : ∀ (b : {b : Exponent n d // b ≠ a}) q, F (some b) q = q b.1 - p b.1 / p a * q a :=
    fun b q => rfl
  refine ⟨Set.range F, Set.finite_range F, ?_, ?_, ?_⟩
  · refine interior_mem F ?_ (fun c => p c + if c = a then 0 else 1) ?_
    · rintro (_ | b)
      · rw [show ⇑(F none) = fun q => (p a)⁻¹ * q a from funext hFn]; fun_prop
      · rw [show ⇑(F (some b)) = fun q => q b.1 - p b.1 / p a * q a from funext (hFs b)]; fun_prop
    · rintro (_ | b)
      · rw [hFn]; simp [ha]
      · rw [hFs]; simp [b.2]; field_simp; ring_nf; norm_num
  · rintro φ ⟨(_ | b), rfl⟩
    · rw [hFn]; simp [ha]
    · rw [hFs]; field_simp; ring_nf; simp
  · intro q hq
    have h0 : 0 ≤ (p a)⁻¹ * q a := by rw [← hFn]; exact hq _ ⟨none, rfl⟩
    have h1 : ∀ c, 0 ≤ q c - (p a)⁻¹ * q a * p c := by
      intro c
      by_cases hc : c = a
      · subst hc; field_simp; simp
      · have := hq _ ⟨some ⟨c, hc⟩, rfl⟩
        rw [hFs] at this
        convert this using 1; field_simp
    intro x
    have hpx := hp x
    set t := (p a)⁻¹ * q a
    have : ∑ c : Exponent n d, q c * (∏ i : Fin n, (x i : ℚ) ^ (c.val i).val) =
        t * ∑ c : Exponent n d, p c * (∏ i : Fin n, (x i : ℚ) ^ (c.val i).val) +
        ∑ c : Exponent n d, (q c - t * p c) * (∏ i : Fin n, (x i : ℚ) ^ (c.val i).val) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [this]
    refine add_nonneg (mul_nonneg h0 hpx) (Finset.sum_nonneg fun c _ => mul_nonneg (h1 c) ?_)
    positivity

end OMA.P272

theorem OMA.solution : type_of% @OMA.S_mo_124968.main := by
  intro n d p hp
  classical
  by_cases h : ∃ a, p a ≠ 0
  · obtain ⟨a, ha⟩ := h
    exact OMA.P272.key p hp a ha
  · simp only [not_exists, not_not] at h
    have hp0 : p = 0 := funext h
    let a : OMA.S_mo_124968.Exponent n d := ⟨fun _ => 0, by simp⟩
    have h1 : (fun _ => (1 : ℚ)) ∈ OMA.S_mo_124968.nonnegative n d := by
      intro x
      exact Finset.sum_nonneg fun c _ => by positivity
    obtain ⟨Φ, h1, h2, -, h4⟩ := OMA.P272.key (fun _ => (1 : ℚ)) h1 a one_ne_zero
    refine ⟨Φ, h1, h2, ?_, h4⟩
    intro φ _
    rw [hp0, map_zero]
