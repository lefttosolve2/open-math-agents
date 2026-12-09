import OMAStatements.S_mo_463226

/-!
# Proof of MathOverflow 463226

We refute the finite-index property of `Out(F_k) × Out(ℤ^a)` inside `Out(F_k × ℤ^a)` for
all `k ≥ 1` and `a ≥ 1`.

Using the shear automorphism `τ(g, z) = (g, z · ψ(g))`, where `ψ : F_k →* ℤ^a` maps every free
generator to `(1, …, 1)`, we show `τ^m(g, z) = (g, z · ψ(g)^m)`. Every inner automorphism of
`F_k × ℤ^a` acts by conjugation and hence fixes `(x, 1)` in the second factor, and every product
automorphism `α × β` likewise maps `(x, 1)` to `(α(x), 1)`. Thus no positive power of `τ` lies in
`Out(F_k) × Out(ℤ^a)` modulo inner automorphisms, whereas a finite-index subgroup must contain
some positive power `τ^m`.
-/

namespace OMA.S_mo_463226_proof

open OMA.S_mo_463226

/-- Shear automorphism `(g, z) ↦ (g, z * ψ g)` for a homomorphism `ψ : F →* Z` into an abelian
group `Z`. -/
private def shearAut {F Z : Type} [Group F] [CommGroup Z] (ψ : F →* Z) : MulAut (F × Z) where
  toFun p := (p.1, p.2 * ψ p.1)
  invFun p := (p.1, p.2 * (ψ p.1)⁻¹)
  left_inv p := by ext <;> simp [mul_assoc]
  right_inv p := by ext <;> simp [mul_assoc]
  map_mul' p q := by
    ext
    · rfl
    · simp [mul_comm, mul_left_comm, mul_assoc]

private lemma shearAut_pow {F Z : Type} [Group F] [CommGroup Z] (ψ : F →* Z) (m : ℕ) (g : F)
    (z : Z) : (shearAut ψ ^ m) (g, z) = (g, z * ψ g ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    change shearAut ψ ((shearAut ψ ^ m) (g, z)) = _
    rw [ih]
    simp [shearAut, pow_succ, mul_assoc]

private lemma main_proof : type_of% @OMA.S_mo_463226.main := by
  intro k a hk ha hfi
  let F := FreeGroup (Fin k)
  let Z := Multiplicative (Fin a → ℤ)
  let e0 : Z := Multiplicative.ofAdd (fun _ : Fin a => (1 : ℤ))
  let ψ : F →* Z := FreeGroup.lift (fun _ : Fin k => e0)
  have : (MulAut.conj : (F × Z) →* MulAut (F × Z)).range.Normal :=
    ⟨by
      rintro _ ⟨c, rfl⟩ σ
      refine ⟨σ c, MulEquiv.ext fun x => ?_⟩
      change MulAut.conj (σ c) x = σ (MulAut.conj c (σ⁻¹ x))
      simp [mul_assoc]⟩
  obtain ⟨m, hm, -, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (@Subgroup.FiniteIndex.index_ne_zero _ _ (outProd F Z) hfi)
    (QuotientGroup.mk' (Inn (F × Z)) (shearAut ψ))
  rw [← map_pow] at hmem
  rcases Subgroup.mem_map.mp hmem with ⟨_, ⟨⟨α, β⟩, rfl⟩, hpEq⟩
  rcases Subgroup.normalClosure_le_normal (N := (MulAut.conj : F × Z →* _).range)
    (fun _ h => h) (QuotientGroup.eq.mp hpEq) with ⟨c, hc⟩
  have hadd : ∀ n : ℕ, (e0 ^ n).toAdd ⟨0, ha⟩ = (n : ℤ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, toAdd_mul, Pi.add_apply, ih]
      simp [e0]
  have key : (e0 ^ m).toAdd ⟨0, ha⟩ = (1 : Z).toAdd ⟨0, ha⟩ :=
    congrArg (fun x : Z => x.toAdd ⟨0, ha⟩) (show e0 ^ m = 1 from ?_)
  · rw [hadd] at key
    simp at key
    omega
  have h1 : ((shearAut ψ ^ m) (FreeGroup.of ⟨0, hk⟩, (1 : Z))).2 = e0 ^ m := by
    rw [shearAut_pow, show ψ (FreeGroup.of ⟨0, hk⟩) = e0 from
      congrFun (FreeGroup.lift.symm_apply_apply (fun _ : Fin k => e0)) ⟨0, hk⟩]
    simp
  rw [← h1, show shearAut ψ ^ m = prodAut F Z (α, β) * MulAut.conj c by rw [hc, mul_inv_cancel_left]]
  simp [prodAut, MulEquiv.prodCongr]

end OMA.S_mo_463226_proof

open OMA.S_mo_463226_proof in
theorem OMA.solution : type_of% @OMA.S_mo_463226.main := main_proof
