import OMAStatements.S_mo_482071
import Mathlib

/-!
Proof for MathOverflow 482071.

Upper bound: in coordinates `x₀, …, x_{n-1}` the `n - 1` hyperplanes `x_j = 0` (`j ≥ 1`) and the
`q` hyperplanes `x₀ = a x₁` (`a ∈ F`) cover `V` and meet in `0`.

Lower bound: write `Wᵢ = ker φᵢ`. A linearly independent subfamily `b` of the `φᵢ` with the same
span has `n` members and gives coordinates on `V`. The `(q - 1) ^ n` vectors with all
`b`-coordinates nonzero lie in no `ker f`, `f ∈ b`, so they are covered by the hyperplanes whose
functional is outside `b`; each such hyperplane contains at most `(q - 1) ^ (n - 1)` of them.
Hence at least `q - 1` indices are outside the (at least `n`) indices with functional in `b`.
-/

open OMA.S_mo_482071 Module

namespace OMA.P_mo_482071

universe u v

theorem finrank_ker {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (f : Module.Dual F V) (hf : f ≠ 0) :
    finrank F (LinearMap.ker f) = finrank F V - 1 := by
  have hr := LinearMap.finrank_range_add_finrank_ker f
  have hle1 : finrank F (LinearMap.range f) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range f)
  have hne : finrank F (LinearMap.range f) ≠ 0 := by
    rw [Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
    exact hf
  omega

theorem lower {F : Type u} {V : Type v} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (n q m : ℕ) (hn : finrank F V = n) (hq : Fintype.card F = q)
    (h2 : 2 ≤ n) (W : Fin m → Submodule F V) (hW : ∀ i, finrank F (W i) = n - 1)
    (hcov : (⋃ i, (W i : Set V)) = Set.univ) (hinf : (⨅ i, W i) = ⊥) : n + q - 1 ≤ m := by
  classical
  haveI : Finite V := Module.finite_of_finite F
  letI : Fintype V := Fintype.ofFinite V
  have hq2 : 2 ≤ q := hq ▸ Fintype.one_lt_card
  -- each hyperplane is the kernel of a nonzero functional
  have hφ : ∀ i, ∃ f : Module.Dual F V, f ≠ 0 ∧ W i = LinearMap.ker f := by
    intro i
    have hlt : W i < ⊤ := by
      refine lt_of_le_of_ne le_top (fun h => ?_)
      have := hW i
      rw [h, finrank_top] at this
      omega
    obtain ⟨f, hf0, hle⟩ := (W i).exists_le_ker_of_lt_top hlt
    refine ⟨f, hf0, Submodule.eq_of_le_of_finrank_eq hle ?_⟩
    rw [hW i, finrank_ker f hf0, hn]
  choose φ hφ0 hφW using hφ
  have hker : ∀ x : V, (∀ i, φ i x = 0) → x = 0 := by
    intro x hx
    have : x ∈ ⨅ i, W i := by
      rw [Submodule.mem_iInf]
      intro i
      rw [hφW i]
      exact hx i
    rw [hinf] at this
    simpa using this
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent F (Set.range φ)
  have hb0 : ∀ x : V, (∀ f ∈ b, f x = 0) → x = 0 := by
    intro x hx
    apply hker
    intro i
    have hle : Submodule.span F b ≤ LinearMap.ker (Module.Dual.eval F V x) := by
      rw [Submodule.span_le]
      intro f hf
      simp [hx f hf]
    have : φ i ∈ Submodule.span F b := by
      rw [hbspan]
      exact Submodule.subset_span ⟨i, rfl⟩
    simpa using hle this
  have hbfin : b.Finite := (Set.finite_range φ).subset hbsub
  letI : Fintype b := hbfin.fintype
  set k := Fintype.card b with hk
  -- coordinates
  let c : V →ₗ[F] (b → F) := LinearMap.pi (fun f => f.1)
  have hc : ∀ x f, c x f = f.1 x := fun x f => rfl
  have hc_inj : Function.Injective c := by
    intro x y h
    have : x - y = 0 := hb0 _ (fun f hf => by
      have := congrFun h ⟨f, hf⟩
      rw [hc, hc] at this
      simp [this])
    exact sub_eq_zero.1 this
  have hcardV : Fintype.card V = q ^ n := by
    rw [Module.card_eq_pow_finrank (K := F), hq, hn]
  have hcardB : Fintype.card (b → F) = q ^ k := by
    rw [Fintype.card_fun, hq]
  have hkn : k = n := by
    have h1 : k ≤ n := by
      have := hbli.fintype_card_le_finrank
      rwa [Subspace.dual_finrank_eq, hn] at this
    have h2' : n ≤ k := by
      have := Fintype.card_le_of_injective c hc_inj
      rw [hcardV, hcardB] at this
      exact (Nat.pow_le_pow_iff_right (by omega)).1 this
    omega
  have hc_bij : Function.Bijective c := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hc_inj, by rw [hcardV, hcardB, hkn]⟩
  -- the vectors with all coordinates nonzero
  let S0 : Finset F := Finset.univ.erase 0
  have hS0 : S0.card = q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hq]
  let T : Finset V := Finset.univ.filter (fun x => ∀ f : b, f.1 x ≠ 0)
  have hT : T.card = (q - 1) ^ k := by
    have : T.card = (Fintype.piFinset (fun _ : b => S0)).card := by
      refine Finset.card_bij (fun x _ => c x) ?_ ?_ ?_
      · intro x hx
        rw [Fintype.mem_piFinset]
        intro f
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp [S0, hc, hx f]
      · intro x _ y _ h
        exact hc_inj h
      · intro g hg
        obtain ⟨x, hx⟩ := hc_bij.2 g
        refine ⟨x, ?_, hx⟩
        rw [Fintype.mem_piFinset] at hg
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        intro f
        have := hg f
        rw [← hx, hc] at this
        simpa [S0] using this
    rw [this, Fintype.card_piFinset, Finset.prod_const, hS0, Finset.card_univ]
  -- a basis of the dual
  have hkd : Fintype.card b = finrank F (Module.Dual F V) := by
    rw [Subspace.dual_finrank_eq, hn, ← hk, hkn]
  let Bs := basisOfLinearIndependentOfCardEqFinrank' (fun f : b => f.1) hbli hkd
  have hBs : ∀ f, Bs f = f.1 := fun f => by simp [Bs]
  -- each hyperplane meets T in at most (q - 1) ^ (k - 1) vectors
  have hfib : ∀ j, (T.filter (fun x => φ j x = 0)).card ≤ (q - 1) ^ (k - 1) := by
    intro j
    have hsum := Bs.sum_repr (φ j)
    obtain ⟨f0, hf0⟩ : ∃ f0, Bs.repr (φ j) f0 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hφ0 j
      rw [← hsum]
      simp [hcon]
    have hcardsub : Fintype.card {f : b // f ≠ f0} = k - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    calc (T.filter (fun x => φ j x = 0)).card
        ≤ (Fintype.piFinset (fun _ : {f : b // f ≠ f0} => S0)).card := by
          refine Finset.card_le_card_of_injOn (fun x f => f.1.1 x) ?_ ?_
          · intro x hx
            simp only [T, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
              Set.mem_setOf_eq] at hx
            simp only [Finset.mem_coe, Fintype.mem_piFinset]
            intro f
            simp [S0, hx.1 f.1]
          · intro x hx y hy hxy
            simp only [T, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
              Set.mem_setOf_eq] at hx hy
            have hz : ∀ f : b, f ≠ f0 → f.1 (x - y) = 0 := by
              intro f hf
              have := congrFun hxy ⟨f, hf⟩
              simp only at this
              simp [this]
            have hψ : φ j (x - y) = 0 := by simp [hx.2, hy.2]
            have h0 : f0.1 (x - y) = 0 := by
              have e := congrArg (fun g : Module.Dual F V => g (x - y)) hsum
              simp only [LinearMap.sum_apply, LinearMap.smul_apply,
                hBs, smul_eq_mul] at e
              rw [Finset.sum_eq_single f0 (fun f _ hf => by rw [hz f hf, mul_zero])
                (by simp), hψ] at e
              exact (mul_eq_zero.1 e).resolve_left hf0
            have : x - y = 0 := hb0 _ (fun f hf => by
              by_cases hff : (⟨f, hf⟩ : b) = f0
              · rw [← hff] at h0; exact h0
              · exact hz ⟨f, hf⟩ hff)
            exact sub_eq_zero.1 this
      _ = (q - 1) ^ (k - 1) := by
          rw [Fintype.card_piFinset, Finset.prod_const, hS0, Finset.card_univ, hcardsub]
  -- the indices whose functional lies in b, and the others
  let I : Finset (Fin m) := Finset.univ.filter (fun i => φ i ∈ b)
  let J : Finset (Fin m) := Finset.univ.filter (fun i => φ i ∉ b)
  have hIJ : I.card + J.card = m := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hI : k ≤ I.card := by
    have hpre : ∀ f : b, ∃ i, φ i = f.1 := fun f => hbsub f.2
    choose idx hidx using hpre
    rw [hk, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn idx ?_ ?_
    · intro f _
      simp only [I, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      rw [hidx f]
      exact f.2
    · intro f _ f' _ h
      apply Subtype.ext
      rw [← hidx f, ← hidx f', h]
  have hcovT : T ⊆ J.biUnion (fun j => T.filter (fun x => φ j x = 0)) := by
    intro x hx
    have hxu : x ∈ ⋃ i, (W i : Set V) := by rw [hcov]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hxu
    have hφx : φ i x = 0 := by
      have : x ∈ W i := hi
      rw [hφW i] at this
      exact this
    have hx' := hx
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
    rw [Finset.mem_biUnion]
    refine ⟨i, ?_, ?_⟩
    · simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hib
      exact hx' ⟨φ i, hib⟩ hφx
    · rw [Finset.mem_filter]
      exact ⟨hx, hφx⟩
  have hJ : (q - 1) ^ k ≤ J.card * (q - 1) ^ (k - 1) := by
    rw [← hT]
    calc T.card ≤ (J.biUnion (fun j => T.filter (fun x => φ j x = 0))).card :=
          Finset.card_le_card hcovT
      _ ≤ ∑ j ∈ J, (T.filter (fun x => φ j x = 0)).card := Finset.card_biUnion_le
      _ ≤ ∑ j ∈ J, (q - 1) ^ (k - 1) := Finset.sum_le_sum (fun j _ => hfib j)
      _ = J.card * (q - 1) ^ (k - 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hk1 : 1 ≤ k := by omega
  have hpos : 0 < (q - 1) ^ (k - 1) := pow_pos (by omega) _
  have hJ' : q - 1 ≤ J.card := by
    have e : (q - 1) ^ k = (q - 1) * (q - 1) ^ (k - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [e] at hJ
    exact Nat.le_of_mul_le_mul_right hJ hpos
  omega

theorem upper {F : Type u} {V : Type v} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (n q : ℕ) (hn : finrank F V = n) (hq : Fintype.card F = q)
    (h2 : 2 ≤ n) : ∃ W : Fin (n + q - 1) → Submodule F V,
        (∀ i, finrank F (W i) = n - 1) ∧
        (⋃ i, (W i : Set V)) = Set.univ ∧
        (⨅ i, W i) = ⊥ := by
  classical
  let e : Basis (Fin n) F V := Module.finBasisOfFinrankEq F V hn
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let ψ : Fin (n - 1) ⊕ F → Module.Dual F V := fun s =>
    match s with
    | Sum.inl j => e.coord ⟨j.1 + 1, by omega⟩
    | Sum.inr a => e.coord i0 - a • e.coord i1
  have hψ0 : ∀ s, ψ s ≠ 0 := by
    intro s h
    cases s with
    | inl j =>
      have := congrArg (fun g : Module.Dual F V => g (e ⟨j.1 + 1, by omega⟩)) h
      simp [ψ] at this
    | inr a =>
      have := congrArg (fun g : Module.Dual F V => g (e i0)) h
      have h01 : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
      simp [ψ, h01] at this
  let eqv : Fin (n + q - 1) ≃ Fin (n - 1) ⊕ F :=
    (finCongr (by omega : n + q - 1 = (n - 1) + q)).trans
      (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _)
        (Fintype.equivFinOfCardEq hq).symm))
  refine ⟨fun i => LinearMap.ker (ψ (eqv i)), ?_, ?_, ?_⟩
  · intro i
    rw [finrank_ker _ (hψ0 _), hn]
  · ext x
    simp only [Set.mem_iUnion, SetLike.mem_coe, LinearMap.mem_ker, Set.mem_univ, iff_true]
    by_cases hx : e.coord i1 x = 0
    · refine ⟨eqv.symm (Sum.inl ⟨0, by omega⟩), ?_⟩
      rw [Equiv.apply_symm_apply]
      exact hx
    · refine ⟨eqv.symm (Sum.inr (e.coord i0 x / e.coord i1 x)), ?_⟩
      rw [Equiv.apply_symm_apply]
      simp only [ψ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ hx, sub_self]
  · rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_iInf] at hx
    have hz : ∀ s, ψ s x = 0 := by
      intro s
      have := hx (eqv.symm s)
      rw [LinearMap.mem_ker, Equiv.apply_symm_apply] at this
      exact this
    rw [Submodule.mem_bot]
    refine e.ext_elem (fun j => ?_)
    simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hj : j.1 = 0
    · have := hz (Sum.inr 0)
      simp only [ψ, zero_smul, sub_zero] at this
      have hj' : j = i0 := Fin.ext hj
      rw [hj', ← Basis.coord_apply]
      exact this
    · have := hz (Sum.inl ⟨j.1 - 1, by omega⟩)
      have hj' : (⟨j.1 - 1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by simp; omega)
      simp only [ψ, hj'] at this
      rw [← Basis.coord_apply]
      exact this

theorem final : ∀ (F : Type u) (V : Type v) [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (n q : ℕ), Module.finrank F V = n → Fintype.card F = q → 2 ≤ n →
    IsLeast {m : ℕ | ∃ W : Fin m → Submodule F V,
        (∀ i, Module.finrank F (W i) = n - 1) ∧
        (⋃ i, (W i : Set V)) = Set.univ ∧
        (⨅ i, W i) = ⊥}
      (n + q - 1) := by
  intro F V _ _ _ _ _ n q hn hq h2
  refine ⟨upper n q hn hq h2, ?_⟩
  rintro m ⟨W, hW, hcov, hinf⟩
  exact lower n q m hn hq h2 W hW hcov hinf

end OMA.P_mo_482071

theorem OMA.solution : type_of% @OMA.S_mo_482071.main :=
  OMA.P_mo_482071.final
