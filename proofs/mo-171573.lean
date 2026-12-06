import OMAStatements.S_mo_171573

namespace OMA.X_mo_171573

open OMA.S_mo_171573

universe u

variable (k : Type u) [Field k]

/-- Translation of functions on the integers. -/
def shift (a : ℤ) : (ℤ → k) →ₗ[k] (ℤ → k) where
  toFun g := fun n => g (n + a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma shift_apply (a : ℤ) (g : ℤ → k) (n : ℤ) : shift k a g n = g (n + a) := rfl

/-- A submodule stable under all translations. -/
def Inv (W : Submodule k (ℤ → k)) : Prop := ∀ g ∈ W, ∀ a : ℤ, shift k a g ∈ W

/-- Translation restricted to an invariant submodule. -/
def shiftR (W : Submodule k (ℤ → k)) (hW : Inv k W) (a : ℤ) : W →ₗ[k] W :=
  (shift k a).restrict (fun g hg => hW g hg a)

lemma shiftR_coe (W : Submodule k (ℤ → k)) (hW : Inv k W) (a : ℤ) (g : W) (n : ℤ) :
    (shiftR k W hW a g : ℤ → k) n = (g : ℤ → k) (n + a) := rfl

lemma repFun_coeff (W : Submodule k (ℤ → k)) (hfd : FiniteDimensional k W) (hW : Inv k W)
    (v : W) (l : W →ₗ[k] k) : RepFun k (fun a => l (shiftR k W hW a v)) := by
  refine ⟨W, inferInstance, inferInstance, hfd, shiftR k W hW, v, l, ?_, ?_, fun n => rfl⟩
  · ext g n
    simp [shiftR_coe]
  · intro a b
    ext g n
    simp [shiftR_coe, add_assoc]

lemma shiftFinite_iff (f : ℤ → k) :
    ShiftFinite k f ↔ ∃ W : Submodule k (ℤ → k), FiniteDimensional k W ∧ f ∈ W ∧ Inv k W :=
  Iff.rfl

lemma shiftFinite_of_repFun {f : ℤ → k} (h : RepFun k f) : ShiftFinite k f := by
  obtain ⟨V, _, _, _, r, v, l, h0, hadd, hf⟩ := h
  let Φ : V →ₗ[k] (ℤ → k) :=
    { toFun := fun w n => l (r n w)
      map_add' := fun x y => by ext n; simp
      map_smul' := fun c x => by ext n; simp }
  refine ⟨LinearMap.range Φ, inferInstance, ⟨v, funext fun n => (hf n).symm⟩, ?_⟩
  rintro _ ⟨w, rfl⟩ a
  refine ⟨r a w, ?_⟩
  ext n
  show l (r n (r a w)) = l (r (n + a) w)
  rw [hadd]
  rfl

lemma repFun_of_shiftFinite {f : ℤ → k} (h : ShiftFinite k f) : RepFun k f := by
  obtain ⟨W, hfd, hf, hW0⟩ := h
  have hW : Inv k W := hW0
  have key := repFun_coeff k W hfd hW ⟨f, hf⟩ ((LinearMap.proj (0 : ℤ)).comp W.subtype)
  have e : (fun a => ((LinearMap.proj (0 : ℤ)).comp W.subtype) (shiftR k W hW a ⟨f, hf⟩)) = f := by
    ext a
    show f (0 + a) = f a
    rw [zero_add]
  rw [e] at key
  exact key

lemma sf_algebraMap (c : k) : ShiftFinite k (algebraMap k (ℤ → k) c) := by
  refine ⟨LinearMap.range (Algebra.linearMap k (ℤ → k)), inferInstance, ⟨c, rfl⟩, ?_⟩
  rintro _ ⟨c', rfl⟩ a
  exact ⟨c', rfl⟩

lemma sf_add {f g : ℤ → k} (hf : ShiftFinite k f) (hg : ShiftFinite k g) :
    ShiftFinite k (f + g) := by
  obtain ⟨W1, hfd1, hf1, hW1⟩ := hf
  obtain ⟨W2, hfd2, hf2, hW2⟩ := hg
  refine ⟨W1 ⊔ W2, inferInstance, Submodule.add_mem_sup hf1 hf2, ?_⟩
  intro x hx a
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  exact Submodule.add_mem_sup (hW1 y hy a) (hW2 z hz a)

lemma sf_mul {f g : ℤ → k} (hf : ShiftFinite k f) (hg : ShiftFinite k g) :
    ShiftFinite k (f * g) := by
  obtain ⟨W1, hfd1, hf1, hW1⟩ := hf
  obtain ⟨W2, hfd2, hf2, hW2⟩ := hg
  have hfg : (W1 * W2).FG :=
    Submodule.FG.mul (Module.Finite.iff_fg.mp hfd1) (Module.Finite.iff_fg.mp hfd2)
  refine ⟨W1 * W2, Module.Finite.iff_fg.mpr hfg, Submodule.mul_mem_mul hf1 hf2, ?_⟩
  intro x hx a
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro m hm n hn
    exact Submodule.mul_mem_mul (hW1 m hm a) (hW2 n hn a)
  · intro y z hy hz
    exact Submodule.add_mem _ hy hz

end OMA.X_mo_171573

open OMA.S_mo_171573 OMA.X_mo_171573 in
theorem OMA.solution : type_of% @OMA.S_mo_171573.main := by
  intro k _
  have hiff : ∀ f, RepFun k f ↔ ShiftFinite k f :=
    fun f => ⟨shiftFinite_of_repFun k, repFun_of_shiftFinite k⟩
  refine ⟨hiff, ?_, ?_, ?_⟩
  · refine ⟨{ carrier := {f | ShiftFinite k f}
              mul_mem' := fun ha hb => sf_mul k ha hb
              add_mem' := fun ha hb => sf_add k ha hb
              algebraMap_mem' := fun c => sf_algebraMap k c }, fun f => (hiff f).symm⟩
  · rintro f ⟨V, _, _, _, r, v, l, h0, hadd, hf⟩
    refine ⟨V, inferInstance, inferInstance, inferInstance, fun a => r (-a), v, l, ?_, ?_, ?_⟩
    · simpa using h0
    · intro a b
      show r (-(a + b)) = r (-a) ∘ₗ r (-b)
      rw [neg_add, hadd]
    · intro n
      exact hf (-n)
  · intro f hf
    obtain ⟨W, hfd, hfW, hW0⟩ := shiftFinite_of_repFun k hf
    have hW : Inv k W := hW0
    let b := Module.finBasis k W
    refine ⟨Module.finrank k W, fun i a => b.coord i (shiftR k W hW a ⟨f, hfW⟩),
      fun i => (b i : ℤ → k), ?_, ?_⟩
    · intro i
      exact ⟨repFun_coeff k W hfd hW ⟨f, hfW⟩ (b.coord i),
        repFun_of_shiftFinite k ⟨W, hfd, (b i).2, hW⟩⟩
    · intro a c
      have h1 := congrArg (fun w : W => (w : ℤ → k) c) (b.sum_repr (shiftR k W hW a ⟨f, hfW⟩))
      simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
        smul_eq_mul] at h1
      rw [add_comm a c]
      exact h1.symm
