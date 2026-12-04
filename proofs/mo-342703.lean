import OMAStatements.S_mo_342703
open OMA.S_mo_342703
open Cardinal

lemma oma_real_power : 𝔠 ^ 𝔠 = 2 ^ 𝔠 := by
  calc
    𝔠 ^ 𝔠 = (2 ^ ℵ₀) ^ 𝔠 := by rw [two_power_aleph0]
    _ = 2 ^ (ℵ₀ * 𝔠) := by rw [power_mul]
    _ = 2 ^ 𝔠 := by
      rw [mul_eq_max le_rfl aleph0_le_continuum, max_eq_right aleph0_le_continuum]

lemma oma_add_card : #(ℝ →+ ℝ) = 𝔠 ^ 𝔠 := by
  classical
  let ι := ↥(Module.Basis.ofVectorSpaceIndex ℚ ℝ)
  let b : Module.Basis ι ℚ ℝ := Module.Basis.ofVectorSpace ℚ ℝ
  haveI : Nonempty ι := by
    by_contra h
    have hz : b.repr (1 : ℝ) = b.repr 0 := by
      ext i
      exact (h ⟨i⟩).elim
    exact one_ne_zero (b.repr.injective hz)
  haveI : Infinite (ι × ℚ) := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact Infinite.of_injective (fun q : ℚ => (i, q)) (fun _ _ h => congrArg Prod.snd h)
  have hm : ℵ₀ ≤ max #ι ℵ₀ := le_max_right _ _
  have hr : 𝔠 ≤ max #ι ℵ₀ := by
    calc
      𝔠 = #(ι →₀ ℚ) := mk_real.symm.trans (mk_congr b.repr.toEquiv)
      _ ≤ #(Finset (ι × ℚ)) := mk_le_of_injective (Finsupp.graph_injective ι ℚ)
      _ = #ι * ℵ₀ := by
        simp only [mk_finset_of_infinite, mk_prod, lift_id, mk_eq_aleph0 ℚ]
      _ ≤ max #ι ℵ₀ * max #ι ℵ₀ := mul_le_mul' (le_max_left _ _) hm
      _ = max #ι ℵ₀ := by rw [mul_eq_max hm hm, max_self]
  have hb : #ι = 𝔠 := by
    apply le_antisymm
    · rw [← mk_real]
      exact mk_le_of_injective b.injective
    · by_contra h
      exact (not_lt_of_ge hr) (max_lt (lt_of_not_ge h) aleph0_lt_continuum)
  have hc : #(ι → ℝ) = 𝔠 ^ 𝔠 := by
    simp only [mk_arrow, lift_id, hb, mk_real]
  apply le_antisymm
  · have h := mk_le_of_injective
      (f := fun f : ℝ →+ ℝ => (f : ℝ → ℝ)) DFunLike.coe_injective
    simpa only [mk_arrow, lift_id, mk_real] using h
  · rw [← hc]
    let e : (ι → ℝ) ≃ₗ[ℚ] (ℝ →ₗ[ℚ] ℝ) := b.constr ℚ
    exact mk_le_of_injective
      (f := fun f : ι → ℝ => (e f).toAddMonoidHom)
      (LinearMap.toAddMonoidHom_injective.comp e.injective)

def oma_flip (f : ℝ → Bool) : Equiv.Perm (ℝ × Bool) where
  toFun p := (p.1, if f p.1 then !p.2 else p.2)
  invFun p := (p.1, if f p.1 then !p.2 else p.2)
  left_inv := by
    rintro ⟨x, b⟩
    cases hx : f x <;> cases b <;> simp [hx]
  right_inv := by
    rintro ⟨x, b⟩
    cases hx : f x <;> cases b <;> simp [hx]

lemma oma_perm_card : 𝔠 ^ 𝔠 = #(Equiv.Perm ℝ) := by
  have he : #(ℝ × Bool) = #ℝ := by
    simp only [mk_prod, lift_id, mk_real, mk_bool]
    have htwo : (2 : Cardinal) ≤ 𝔠 :=
      (le_of_lt (by simpa using natCast_lt_aleph0 2)).trans aleph0_le_continuum
    exact mul_eq_left aleph0_le_continuum htwo (by simp)
  obtain ⟨e⟩ := Cardinal.eq.mp he
  apply le_antisymm
  · rw [oma_real_power, ← mk_congr e.permCongr]
    have h := mk_le_of_injective (f := oma_flip) (by
      intro f g hfg
      funext x
      have hx := congrArg (fun p : Equiv.Perm (ℝ × Bool) => (p (x, false)).2) hfg
      change (if f x then true else false) = (if g x then true else false) at hx
      cases hf : f x <;> cases hg : g x <;> simp_all)
    simpa only [mk_arrow, lift_id, mk_bool, mk_real] using h
  · have h := mk_le_of_injective
      (f := fun f : Equiv.Perm ℝ => (f : ℝ → ℝ))
      (fun f g h => Equiv.ext (fun x => congrFun h x))
    simpa only [mk_arrow, lift_id, mk_real] using h

lemma oma_cont_card : #{f : ℝ →+ ℝ // Continuous f} = 𝔠 := by
  rw [← mk_real]
  apply le_antisymm
  · apply mk_le_of_injective (f := fun f : {f : ℝ →+ ℝ // Continuous f} => f.val 1)
    intro f g h
    have hlin : f.val.toRealLinearMap f.property = g.val.toRealLinearMap g.property :=
      ContinuousLinearMap.ext_ring h
    apply Subtype.ext
    apply AddMonoidHom.ext
    exact fun x => DFunLike.congr_fun hlin x
  · let f (a : ℝ) : ℝ →+ ℝ :=
      { toFun := fun x => x * a
        map_zero' := zero_mul a
        map_add' := fun x y => add_mul x y a }
    let g (a : ℝ) : {f : ℝ →+ ℝ // Continuous f} :=
      ⟨f a, continuous_id.mul continuous_const⟩
    apply mk_le_of_injective (f := g)
    intro a b h
    have h' := congrArg (fun p : {f : ℝ →+ ℝ // Continuous f} => p.val 1) h
    change 1 * a = 1 * b at h'
    simpa only [one_mul] using h'

theorem OMA.solution : type_of% @OMA.S_mo_342703.main := by
  exact ⟨oma_add_card, oma_perm_card, oma_real_power, oma_cont_card⟩
