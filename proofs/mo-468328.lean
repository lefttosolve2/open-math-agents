import OMAStatements.S_mo_468328
import Mathlib

namespace OMA.P_mo_468328

open Module OMA.S_mo_468328

universe u v

lemma create_coe {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (W : Submodule 𝕜 V) :
    ∀ (n : ℕ) (T : Fin n → End 𝕜 V) (T' : Fin n → End 𝕜 W),
      (∀ i (x : W), ((T' i x : W) : V) = T i x) →
      ∀ (s : Fin n → Bool) (v : W), ((create T' s v : W) : V) = create T s (v : V)
  | 0, _, _, _, _, _ => rfl
  | n + 1, T, T', h, s, v => by
    have ih := create_coe W n (fun i => T i.succ) (fun i => T' i.succ) (fun i x => h i.succ x)
      (fun i => s i.succ) v
    simp only [create]
    split_ifs
    · rw [h, ih]
    · exact ih

lemma adjoint_restrict {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (W : Submodule 𝕜 V) (T : End 𝕜 V) (hT : ∀ x ∈ W, T x ∈ W)
    (hT' : ∀ x ∈ W, T.adjoint x ∈ W) :
    (T.restrict hT).adjoint = T.adjoint.restrict hT' := by
  symm
  rw [LinearMap.eq_adjoint_iff]
  intro x y
  simp only [Submodule.coe_inner, LinearMap.restrict_coe_apply]
  rw [LinearMap.adjoint_inner_left]

theorem aux {𝕜 : Type v} [RCLike 𝕜] : ∀ (n : ℕ) (V : Type u) [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V] (A : Fin n → End 𝕜 V),
    (∀ i j, A i * A j + A j * A i = 0) →
    (∀ i j, (A i).adjoint * (A j).adjoint + (A j).adjoint * (A i).adjoint = 0) →
    (∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0) →
    ∃ (m : ℕ) (vacuum : Fin m → V) (b : Basis (Fin m × (Fin n → Bool)) 𝕜 V),
      (∀ i j, A i (vacuum j) = 0) ∧
      ∀ j s, b (j, s) = create (fun i => (A i).adjoint) s (vacuum j) := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ A _ _ _
    refine ⟨finrank 𝕜 V, fun j => Module.finBasis 𝕜 V j,
      (Module.finBasis 𝕜 V).reindex (Equiv.prodUnique (Fin _) (Fin 0 → Bool)).symm,
      fun i => i.elim0, ?_⟩
    intro j s
    simp [Basis.reindex_apply, create]
  | succ n ih =>
    intro V _ _ _ A h1 h2 h3
    have r1 : ∀ i j x, A i (A j x) + A j (A i x) = 0 := fun i j x => by
      have := congrArg (fun T : End 𝕜 V => T x) (h1 i j)
      simpa using this
    have r3 : ∀ i j x, A i ((A j).adjoint x) + (A j).adjoint (A i x) = if i = j then x else 0 :=
      fun i j x => by
        have := congrArg (fun T : End 𝕜 V => T x) (h3 i j)
        split_ifs at this ⊢ <;> simpa using this
    have r2 : ∀ i j x, (A i).adjoint ((A j).adjoint x) + (A j).adjoint ((A i).adjoint x) = 0 :=
      fun i j x => by
        have := congrArg (fun T : End 𝕜 V => T x) (h2 i j)
        simpa using this
    let W : Submodule 𝕜 V := LinearMap.ker (A 0)
    have hA : ∀ i : Fin n, ∀ x ∈ W, A i.succ x ∈ W := fun i x hx => by
      simp only [W, LinearMap.mem_ker] at hx ⊢
      have := r1 0 i.succ x
      rw [hx, map_zero, add_zero] at this
      exact this
    have hB : ∀ i : Fin n, ∀ x ∈ W, (A i.succ).adjoint x ∈ W := fun i x hx => by
      simp only [W, LinearMap.mem_ker] at hx ⊢
      have := r3 0 i.succ x
      rw [if_neg (Fin.succ_ne_zero i).symm, hx, map_zero, add_zero] at this
      exact this
    let A' : Fin n → End 𝕜 W := fun i => (A i.succ).restrict (hA i)
    have hadj : ∀ i, (A' i).adjoint = (A i.succ).adjoint.restrict (hB i) := fun i =>
      adjoint_restrict W _ (hA i) (hB i)
    have h1' : ∀ i j, A' i * A' j + A' j * A' i = 0 := fun i j => by
      ext x
      simp only [A', LinearMap.add_apply, Module.End.mul_apply, LinearMap.restrict_coe_apply,
        Submodule.coe_add, LinearMap.zero_apply, ZeroMemClass.coe_zero]
      exact r1 _ _ _
    have h2' : ∀ i j, (A' i).adjoint * (A' j).adjoint + (A' j).adjoint * (A' i).adjoint = 0 :=
      fun i j => by
        rw [hadj, hadj]
        ext x
        simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.restrict_coe_apply,
          Submodule.coe_add, LinearMap.zero_apply, ZeroMemClass.coe_zero]
        exact r2 _ _ _
    have h3' : ∀ i j, A' i * (A' j).adjoint + (A' j).adjoint * A' i =
        if i = j then 1 else 0 := fun i j => by
      rw [hadj]
      ext x
      simp only [A', LinearMap.add_apply, Module.End.mul_apply, LinearMap.restrict_coe_apply,
        Submodule.coe_add]
      rw [r3]
      by_cases hij : i = j
      · subst hij; simp
      · rw [if_neg (fun h => hij (Fin.succ_injective _ h)), if_neg hij]
        simp
    obtain ⟨m, vac, b', hvac, hb'⟩ := ih W A' h1' h2' h3'
    -- the family
    let F : Fin m × (Fin (n + 1) → Bool) → V := fun k =>
      create (fun i => (A i).adjoint) k.2 (vac k.1 : V)
    have hcoe : ∀ (s' : Fin n → Bool) (w : W),
        ((create (fun i => (A' i).adjoint) s' w : W) : V) =
          create (fun i : Fin n => (A i.succ).adjoint) s' (w : V) :=
      create_coe W n _ _ (fun i x => by rw [hadj]; rfl)
    have hF : ∀ j (c : Bool) (s' : Fin n → Bool),
        F (j, Fin.cons c s') = if c then (A 0).adjoint (b' (j, s') : V) else (b' (j, s') : V) := by
      intro j c s'
      simp only [F, create, Fin.cons_zero, Fin.cons_succ]
      rw [hb', hcoe]
    have hA0B0 : ∀ w ∈ W, A 0 ((A 0).adjoint w) = w := fun w hw => by
      have := r3 0 0 w
      simp only [if_true] at this
      rw [show A 0 w = 0 from hw, map_zero, add_zero] at this
      exact this
    have hli : LinearIndependent 𝕜 F := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      let e : Bool × (Fin m × (Fin n → Bool)) ≃ Fin m × (Fin (n + 1) → Bool) :=
        { toFun := fun p => (p.2.1, Fin.cons p.1 p.2.2)
          invFun := fun k => (k.2 0, (k.1, Fin.tail k.2))
          left_inv := fun p => by simp
          right_inv := fun k => by simp }
      rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool] at hg
      simp only [e, Equiv.coe_fn_mk, hF, if_true] at hg
      have hb1 := b'.linearIndependent
      rw [Fintype.linearIndependent_iff] at hb1
      set w1 : W := ∑ k, g (k.1, Fin.cons false k.2) • b' k with hw1
      set w2 : W := ∑ k, g (k.1, Fin.cons true k.2) • b' k with hw2
      have hg' : (A 0).adjoint (w2 : V) + (w1 : V) = 0 := by
        rw [hw1, hw2]
        simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul]
        exact hg
      have hw2z : (w2 : V) = 0 := by
        have := congrArg (A 0) hg'
        rw [map_add, hA0B0 _ w2.2, show A 0 (w1 : V) = 0 from w1.2, add_zero, map_zero] at this
        exact this
      have hw1z : (w1 : V) = 0 := by rw [hw2z, map_zero, zero_add] at hg'; exact hg'
      have g1 := hb1 _ (Subtype.ext hw1z)
      have g2 := hb1 _ (Subtype.ext hw2z)
      rintro ⟨j, s⟩
      have hs : s = Fin.cons (s 0) (Fin.tail s) := (Fin.cons_self_tail s).symm
      rw [hs]
      cases s 0
      · exact g1 (j, Fin.tail s)
      · exact g2 (j, Fin.tail s)
    have hsp : ⊤ ≤ Submodule.span 𝕜 (Set.range F) := by
      intro x _
      have memW : ∀ w : W, (w : V) ∈ Submodule.span 𝕜 (Set.range F) ∧
          (A 0).adjoint (w : V) ∈ Submodule.span 𝕜 (Set.range F) := by
        intro w
        have hw := b'.sum_repr w
        have hwV : (w : V) = ∑ k, b'.repr w k • (b' k : V) := by
          nth_rewrite 1 [← hw]
          simp only [Submodule.coe_sum, Submodule.coe_smul]
        constructor
        · rw [hwV]
          refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
          refine Submodule.subset_span ⟨(k.1, Fin.cons false k.2), ?_⟩
          rw [hF]; rfl
        · rw [hwV, map_sum]
          refine Submodule.sum_mem _ fun k _ => ?_
          rw [map_smul]
          refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(k.1, Fin.cons true k.2), ?_⟩)
          rw [hF]; rfl
      have hAA : A 0 (A 0 x) = 0 := by
        have := r1 0 0 x
        have h2 : (2 : 𝕜) • A 0 (A 0 x) = 0 := by rw [two_smul]; exact this
        exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
      have hx1 : x - (A 0).adjoint (A 0 x) ∈ W := by
        show A 0 (x - (A 0).adjoint (A 0 x)) = 0
        have := r3 0 0 (A 0 x)
        simp only [if_true, hAA, map_zero, add_zero] at this
        rw [map_sub, this, sub_self]
      have hx2 : A 0 x ∈ W := hAA
      have : x = ((⟨_, hx1⟩ : W) : V) + (A 0).adjoint ((⟨_, hx2⟩ : W) : V) := by simp
      rw [this]
      exact Submodule.add_mem _ (memW _).1 (memW _).2
    refine ⟨m, fun j => (vac j : V), Basis.mk hli hsp, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · exact (vac j).2
      · have := congrArg Subtype.val (hvac i' j)
        simpa [A'] using this
    · intro j s
      rw [Basis.mk_apply]

end OMA.P_mo_468328

open Module OMA.S_mo_468328 in
theorem OMA.solution : type_of% @OMA.S_mo_468328.main := by
  intro 𝕜 V _ _ _ _ n A h1 h2 h3
  exact OMA.P_mo_468328.aux n V A h1 h2 h3
