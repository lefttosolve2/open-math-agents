import OMAStatements.S_mo_362768
import Mathlib

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
open Equiv in
theorem OMA.S3_aut_inner (φ : Perm (Fin 3) ≃* Perm (Fin 3)) :
    ∃ σ : Perm (Fin 3), ∀ x, φ x = σ * x * σ⁻¹ := by
  have key : ∀ a b : Perm (Fin 3), a * a = 1 → b * b * b = 1 → a ≠ 1 → b ≠ 1 →
      ∃ σ : Perm (Fin 3), a = σ * swap 0 1 * σ⁻¹ ∧ b = σ * finRotate 3 * σ⁻¹ := by decide
  have gen : ∀ x : Perm (Fin 3), x = 1 ∨ x = swap 0 1 ∨ x = finRotate 3 ∨
      x = finRotate 3 * finRotate 3 ∨ x = swap 0 1 * finRotate 3 ∨
      x = swap 0 1 * (finRotate 3 * finRotate 3) := by decide
  obtain ⟨σ, h1, h2⟩ := key (φ (swap 0 1)) (φ (finRotate 3))
    (by rw [← map_mul, show swap (0 : Fin 3) 1 * swap 0 1 = 1 by decide, map_one])
    (by rw [← map_mul, ← map_mul, show finRotate 3 * finRotate 3 * finRotate 3 = 1 by decide,
      map_one])
    (fun h => absurd (φ.injective (h.trans (map_one φ).symm)) (by decide))
    (fun h => absurd (φ.injective (h.trans (map_one φ).symm)) (by decide))
  refine ⟨σ, fun x => ?_⟩
  rcases gen x with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [map_mul, map_one, h1, h2] <;> group

theorem OMA.S3_center : ∀ x : Equiv.Perm (Fin 3), (∀ y, x * y = y * x) → x = 1 := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_362768.main := by
  intro H _
  refine ⟨fun f => ?_⟩
  have conj : ∀ h : H, ∃ n : H, n ∈ commutator H ∧
      ∀ m : H, m ∈ commutator H → h * m * h⁻¹ = n * m * n⁻¹ := by
    intro h
    obtain ⟨σ, hσ⟩ := OMA.S3_aut_inner (f.symm.trans ((MulAut.conjNormal h).trans f))
    refine ⟨(f.symm σ : H), (f.symm σ).2, fun m hm => ?_⟩
    have e : (MulAut.conjNormal h ⟨m, hm⟩ : commutator H) =
        f.symm σ * ⟨m, hm⟩ * (f.symm σ)⁻¹ := by
      apply f.injective
      have := hσ (f ⟨m, hm⟩)
      simpa [map_mul] using this
    have := congrArg Subtype.val e
    simpa using this
  have center : ∀ z : H, z ∈ commutator H → (∀ m ∈ commutator H, z * m = m * z) → z = 1 := by
    intro z hzN hcomm
    have hy : ∀ y : Equiv.Perm (Fin 3), f ⟨z, hzN⟩ * y = y * f ⟨z, hzN⟩ := by
      intro y
      obtain ⟨m, rfl⟩ := f.surjective y
      rw [← map_mul, ← map_mul]
      congr 1
      ext
      simp [hcomm m m.2]
    have h3 := OMA.S3_center _ hy
    have : (⟨z, hzN⟩ : commutator H) = 1 := f.injective (by rw [h3, map_one])
    exact congrArg Subtype.val this
  let χ : commutator H →* ℤˣ := Equiv.Perm.sign.comp f.toMonoidHom
  let K : Subgroup H := Subgroup.map (commutator H).subtype χ.ker
  have hK : commutator H ≤ K := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨g1, g2, rfl⟩
    obtain ⟨n1, hn1, hc1⟩ := conj g1
    obtain ⟨n2, hn2, hc2⟩ := conj g2
    have hk : ∀ m ∈ commutator H, (n1⁻¹ * g1) * m = m * (n1⁻¹ * g1) := by
      intro m hm
      calc n1⁻¹ * g1 * m = n1⁻¹ * (g1 * m * g1⁻¹) * g1 := by group
        _ = m * (n1⁻¹ * g1) := by rw [hc1 m hm]; group
    have hz : (n1⁻¹ * g1) * g2 * (n1⁻¹ * g1)⁻¹ * g2⁻¹ = 1 := by
      apply center
      · have := Subgroup.commutator_mem_commutator (Subgroup.mem_top (n1⁻¹ * g1))
          (Subgroup.mem_top g2)
        rw [commutatorElement_def] at this
        exact this
      · intro m hm
        have hm' : g2⁻¹ * m * g2 ∈ commutator H := by
          have := (inferInstance : (commutator H).Normal).conj_mem m hm g2⁻¹
          simpa using this
        have hki : (n1⁻¹ * g1)⁻¹ * (g2⁻¹ * m * g2) = (g2⁻¹ * m * g2) * (n1⁻¹ * g1)⁻¹ := by
          rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hk _ hm']; group
        calc n1⁻¹ * g1 * g2 * (n1⁻¹ * g1)⁻¹ * g2⁻¹ * m
            = n1⁻¹ * g1 * g2 * ((n1⁻¹ * g1)⁻¹ * (g2⁻¹ * m * g2)) * g2⁻¹ := by group
          _ = n1⁻¹ * g1 * g2 * ((g2⁻¹ * m * g2) * (n1⁻¹ * g1)⁻¹) * g2⁻¹ := by rw [hki]
          _ = (n1⁻¹ * g1) * m * (g2 * (n1⁻¹ * g1)⁻¹ * g2⁻¹) := by group
          _ = m * (n1⁻¹ * g1 * g2 * (n1⁻¹ * g1)⁻¹ * g2⁻¹) := by rw [hk m hm]; group
    have heq : g1 * g2 * g1⁻¹ * g2⁻¹ = n1 * n2 * n1⁻¹ * n2⁻¹ := by
      calc g1 * g2 * g1⁻¹ * g2⁻¹
          = n1 * ((n1⁻¹ * g1) * g2 * (n1⁻¹ * g1)⁻¹ * g2⁻¹) * (g2 * n1⁻¹ * g2⁻¹) := by group
        _ = n1 * (n2 * n1⁻¹ * n2⁻¹) := by rw [hz, hc2 n1⁻¹ (inv_mem hn1)]; group
        _ = n1 * n2 * n1⁻¹ * n2⁻¹ := by group
    let a : commutator H := ⟨n1, hn1⟩
    let b : commutator H := ⟨n2, hn2⟩
    refine ⟨a * b * a⁻¹ * b⁻¹, ?_, ?_⟩
    · show χ (a * b * a⁻¹ * b⁻¹) = 1
      simp only [map_mul, map_inv]
      rw [mul_comm (χ a) (χ b)]
      group
    · simp [a, b, commutatorElement_def, heq]
  have hs : (f.symm (Equiv.swap 0 1) : H) ∈ K := hK (f.symm (Equiv.swap 0 1)).2
  obtain ⟨y, hy, hyeq⟩ := hs
  have : y = f.symm (Equiv.swap 0 1) := Subtype.ext hyeq
  have hy' : χ y = 1 := hy
  rw [this] at hy'
  simp [χ] at hy'
