import OMAStatements.S_mo_371249
open OMA.S_mo_371249 Module Polynomial MulAction

namespace ResidueLaw

variable {G H K : Type} [Group G] [Group H] [Fintype G] [Fintype H]
    [DecidableEq G] [DecidableEq H] [Field K]

noncomputable section

lemma reduce {R : Type} [CommRing R] (ρ : R →+* K) (a s : G → R)
    (h : (regular a).charpoly = ∏ g, (X - C (s g))) :
    Set.range (ρ ∘ s) = spectrum K (regular (ρ ∘ a)) := by
  ext z
  have hm : regular (ρ ∘ a) = (regular a).map ρ := rfl
  rw [hm, Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, h]
  simp [Polynomial.IsRoot, Polynomial.map_prod, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff, sub_eq_zero]
  exact exists_congr fun _ => eq_comm

lemma apply_reg (a v : G → K) (x : G) :
    (regular a).toLin' v x = ∑ g, a g * v (g⁻¹ * x) := by
  rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  symm
  apply Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight x))
  intro g
  simp [regular, ← mul_assoc]

lemma push_eq (f : G →* H) (a : G → K) (w : H → K) (x : G) :
    (regular (push f a)).toLin' w (f x) = (regular a).toLin' (w ∘ f) x := by
  rw [apply_reg, apply_reg, ← Finset.sum_fiberwise Finset.univ f
    (fun g => a g * (w ∘ f) (g⁻¹ * x))]
  apply Finset.sum_congr rfl
  intro h _
  rw [push, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro g hg
  simp only [Function.comp_apply, map_mul, map_inv, (Finset.mem_filter.mp hg).2]

lemma fixed_eigen (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    (N : Subgroup G) (hn : IsPGroup p N) (a : G → K) (z : K)
    (hz : z ∈ spectrum K (regular a)) :
    ∃ v : G → K, (regular a).toLin' v = z • v ∧ v ≠ 0 ∧
      ∀ n : N, ∀ x : G, v (x * n.val) = v x := by
  classical
  rw [← Matrix.spectrum_toLin', ← End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  rw [End.hasEigenvector_iff] at hv
  let tr : N → (G → K) →ₗ[ZMod p] (G → K) := fun n =>
    { toFun := fun w x => w (x * n.val)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have htr (m n : N) (w : G → K) : tr m (tr n w) = tr (m * n) w := by
    funext x
    exact congrArg w (mul_assoc x m.val n.val)
  let orbitV := fun n : N => tr n v
  let E := Submodule.span (ZMod p) (Set.range orbitV)
  have hE : E ≤ (End.eigenspace (regular a).toLin' z).restrictScalars (ZMod p) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    change tr n v ∈ End.eigenspace (regular a).toLin' z
    rw [End.mem_eigenspace_iff]
    funext x
    have hh := congrFun (End.mem_eigenspace_iff.mp hv.1) (x * n.val)
    rw [apply_reg] at hh ⊢
    simpa [tr, mul_assoc] using hh
  have closed (m : N) : E ≤ E.comap (tr m) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    change tr m (tr n v) ∈ E
    rw [htr]
    exact Submodule.subset_span ⟨m * n, rfl⟩
  let act : MulAction N E :=
    { smul := fun m w => ⟨tr m w.val, closed m w.property⟩
      one_smul := fun w => Subtype.ext (funext fun x => congrArg w.val (mul_one x))
      mul_smul := fun m n w => Subtype.ext (htr m n w.val).symm }
  have : Module.Finite (ZMod p) E := Module.Finite.span_of_finite _ (Set.finite_range orbitV)
  have : Finite E := Module.finite_of_finite (ZMod p)
  have : Nontrivial E := by
    refine ⟨⟨⟨orbitV 1, Submodule.subset_span ⟨1, rfl⟩⟩, 0, ?_⟩⟩
    intro he
    apply hv.2
    have he' : orbitV 1 = 0 := congrArg Subtype.val he
    simpa [orbitV, tr, funext_iff] using he'
  have hd : p ∣ Nat.card E := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_eq_fintype_card, ZMod.card]
    apply dvd_pow_self
    exact (Module.finrank_pos (R := ZMod p) (M := E)).ne'
  have h0 : (0 : E) ∈ fixedPoints N E := fun n => Subtype.ext (map_zero (tr n))
  obtain ⟨w, hw, hne⟩ := hn.exists_fixed_point_of_prime_dvd_card_of_fixed_point E hd h0
  refine ⟨w.val, End.mem_eigenspace_iff.mp (hE w.property), ?_, fun n x => ?_⟩
  · exact fun he => hne (Subtype.ext he.symm)
  · exact congrFun (congrArg Subtype.val (hw n)) x

end
end ResidueLaw

namespace ResidueLaw
variable {G H K : Type} [Group G] [Group H] [Fintype G] [Fintype H]
    [DecidableEq G] [DecidableEq H] [Field K]

lemma descend (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    (f : G →* H) (hf : Function.Surjective f) (hn : IsPGroup p f.ker)
    (a : G → K) : spectrum K (regular a) = spectrum K (regular (push f a)) := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨v, hv, hv0, hfix⟩ := fixed_eigen p f.ker hn a z hz
    have hsurj := hf
    choose r hr using hsurj
    let w := v ∘ r
    have vw : w ∘ f = v := by
      funext x
      let u : f.ker := ⟨x⁻¹ * r (f x), by simp [MonoidHom.mem_ker, hr]⟩
      simpa [w, u] using hfix u x
    rw [← Matrix.spectrum_toLin', ← End.hasEigenvalue_iff_mem_spectrum]
    apply End.hasEigenvalue_of_hasEigenvector (x := w)
    rw [End.hasEigenvector_iff, End.mem_eigenspace_iff]
    constructor
    · funext y
      obtain ⟨x, rfl⟩ := hf y
      rw [push_eq, vw, hv]
      exact congrArg (fun t : G → K => (z • t) x) vw.symm
    · intro hw
      exact hv0 (vw.symm.trans (by rw [hw]; rfl))
  · intro hz
    rw [← Matrix.spectrum_toLin', ← End.hasEigenvalue_iff_mem_spectrum] at hz ⊢
    obtain ⟨w, hw⟩ := hz.exists_hasEigenvector
    rw [End.hasEigenvector_iff, End.mem_eigenspace_iff] at hw
    apply End.hasEigenvalue_of_hasEigenvector (x := w ∘ f)
    rw [End.hasEigenvector_iff, End.mem_eigenspace_iff]
    constructor
    · funext x
      rw [← push_eq, hw.1]
      rfl
    · intro h
      apply hw.2
      funext y
      obtain ⟨x, rfl⟩ := hf y
      exact congrFun h x
end ResidueLaw

theorem OMA.solution : type_of% @OMA.S_mo_371249.main := by
  intro p hp R K iR iK iA ρ H gH tH dH I G gG tG dG f hf hn Ω P b hb a vals ha hs
  dsimp only
  have h : ∀ ω i, Set.range (ρ ∘ vals ω i) =
      spectrum K (regular (algebraMap (ZMod p) K ∘ b ω)) := by
    intro ω i
    rw [ResidueLaw.reduce ρ (a ω i) _ (hs ω i), ResidueLaw.descend p (f i) (hf i) (hn i), ha]
  refine ⟨h, fun U => ?_⟩
  have e : (fun ω i => Set.range (ρ ∘ vals ω i)) =
      (fun c : H → ZMod p => fun _ : I => spectrum K (regular (algebraMap (ZMod p) K ∘ c))) ∘ b :=
    funext fun ω => funext (h ω)
  rw [e, Set.preimage_comp, hb]
  rfl

