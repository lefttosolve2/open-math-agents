import OMAStatements.S_mo_377974
import Mathlib

namespace OMA.MO377974

open Topology Filter Pointwise Classical

/-- The index set: the Cantor set. -/
abbrev I : Type := ℕ → Bool

/-- The group: finitely supported functions on the Cantor set with values in `ZMod 2`. -/
abbrev V : Type := I →₀ ZMod 2

section general

variable {α β : Type}

/-- Indicator of a set with values `0, 1` in `ℕ`. -/
noncomputable def chi (S : Set α) : α → ℕ := fun a => if a ∈ S then 1 else 0

/-- The character of `α →₀ ZMod 2` attached to a set `S`: parity of the weight on `S`. -/
noncomputable def lam (S : Set α) : (α →₀ ZMod 2) →+ ZMod 2 :=
  (Finsupp.applyAddHom 1).comp (Finsupp.mapDomain.addMonoidHom (chi S))

theorem lam_apply (S : Set α) (v : α →₀ ZMod 2) : lam S v = (Finsupp.mapDomain (chi S) v) 1 := rfl

theorem lam_single (S : Set α) (a : α) (c : ZMod 2) :
    lam S (Finsupp.single a c) = if a ∈ S then c else 0 := by
  rw [lam_apply, Finsupp.mapDomain_single, Finsupp.single_apply]
  by_cases h : a ∈ S <;> simp [chi, h]

theorem chi_comp (g : α → β) (T : Set β) : chi T ∘ g = chi (g ⁻¹' T) := by
  funext a
  simp [chi]

theorem lam_comp (g : α → β) (T : Set β) (v : α →₀ ZMod 2) :
    lam T (Finsupp.mapDomain g v) = lam (g ⁻¹' T) v := by
  rw [lam_apply, lam_apply, ← Finsupp.mapDomain_comp, chi_comp]

theorem lam_singleton (a : α) (w : α →₀ ZMod 2) : lam {a} w = w a := by
  have h : lam ({a} : Set α) = Finsupp.applyAddHom a := by
    apply Finsupp.addHom_ext
    intro b c
    rw [lam_single]
    simp [Finsupp.single_apply]
  rw [h]; rfl

theorem lam_split (S C : Set α) : lam S = lam (S ∩ C) + lam (S \ C) := by
  apply Finsupp.addHom_ext
  intro a c
  simp only [AddMonoidHom.add_apply, lam_single]
  by_cases h1 : a ∈ S <;> by_cases h2 : a ∈ C <;> simp [h1, h2]

theorem lam_empty : lam (∅ : Set α) = 0 := by
  apply Finsupp.addHom_ext
  intro a c
  simp [lam_single]

theorem lam_eq_zero (T : Set α) (w : α →₀ ZMod 2) (h : ∀ a ∈ w.support, a ∉ T) :
    lam T w = 0 := by
  conv_lhs => rw [← Finsupp.sum_single w]
  rw [Finsupp.sum, map_sum]
  apply Finset.sum_eq_zero
  intro a ha
  rw [lam_single, if_neg (h a ha)]

end general

/-- The basic open subgroups: kernels of the push-forward along a countable partition. -/
noncomputable def U (g : I → ℕ) : AddSubgroup V := (Finsupp.mapDomain.addMonoidHom g).ker

theorem mem_U (g : I → ℕ) (v : V) : v ∈ U g ↔ Finsupp.mapDomain g v = 0 := Iff.rfl

theorem U_coarsen (k : I → ℕ) (f : ℕ → ℕ) (v : V) (hv : v ∈ U k) : v ∈ U (f ∘ k) := by
  rw [mem_U] at hv ⊢
  rw [Finsupp.mapDomain_comp, hv, Finsupp.mapDomain_zero]

/-- The group filter basis of all `U g`. -/
noncomputable def B : AddGroupFilterBasis V :=
  addGroupFilterBasisOfComm (Set.range fun g : I → ℕ => ((U g : AddSubgroup V) : Set V))
    ⟨_, ⟨fun _ => 0, rfl⟩⟩
    (by
      rintro _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
      refine ⟨_, ⟨fun i => Nat.pair (g i) (h i), rfl⟩, ?_⟩
      intro v hv
      have h1 := U_coarsen _ (fun m => (Nat.unpair m).1) v hv
      have h2 := U_coarsen _ (fun m => (Nat.unpair m).2) v hv
      have e1 : ((fun m => (Nat.unpair m).1) ∘ fun i => Nat.pair (g i) (h i)) = g := by
        funext i; simp
      have e2 : ((fun m => (Nat.unpair m).2) ∘ fun i => Nat.pair (g i) (h i)) = h := by
        funext i; simp
      rw [e1] at h1
      rw [e2] at h2
      exact ⟨h1, h2⟩)
    (by rintro _ ⟨g, rfl⟩; exact (U g).zero_mem)
    (by
      rintro _ ⟨g, rfl⟩
      refine ⟨_, ⟨g, rfl⟩, ?_⟩
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact (U g).add_mem ha hb)
    (by
      rintro _ ⟨g, rfl⟩
      exact ⟨_, ⟨g, rfl⟩, fun a ha => (U g).neg_mem ha⟩)

theorem U_mem_B (g : I → ℕ) : ((U g : AddSubgroup V) : Set V) ∈ B := ⟨g, rfl⟩

/-- A two-valued finitely additive set function coming from a net of vectors, which vanishes on
points, vanishes identically. -/
theorem key (F : Filter V) [F.NeBot] (ξ : (I → ℕ) → (ℕ →₀ ZMod 2))
    (hξ : ∀ g, ∀ᶠ v in F, Finsupp.mapDomain g v = ξ g)
    (h0 : ∀ i : I, ξ (chi {i}) 1 = 0) : ∀ g, ξ g = 0 := by
  classical
  intro g
  by_contra hg
  obtain ⟨n₀, hn₀⟩ : ∃ n, ξ g n ≠ 0 := by
    by_contra h
    push Not at h
    exact hg (Finsupp.ext h)
  set Φ : Set I → ZMod 2 := fun S => ξ (chi S) 1 with hΦ
  have hΦev : ∀ S, ∀ᶠ v in F, lam S v = Φ S := fun S =>
    (hξ (chi S)).mono fun v hv => by rw [lam_apply, hv]
  have hΦsplit : ∀ S C, Φ S = Φ (S ∩ C) + Φ (S \ C) := by
    intro S C
    obtain ⟨v, h1, h2, h3⟩ := ((hΦev S).and ((hΦev (S ∩ C)).and (hΦev (S \ C)))).exists
    rw [← h1, ← h2, ← h3, lam_split S C]
    rfl
  have hΦempty : Φ ∅ = 0 := by
    obtain ⟨v, h1⟩ := (hΦev ∅).exists
    rw [← h1, lam_empty]
    rfl
  have hΦg : ∀ (k : I → ℕ) (T : Set ℕ), Φ (k ⁻¹' T) = lam T (ξ k) := by
    intro k T
    obtain ⟨v, h1, h2⟩ := ((hΦev (k ⁻¹' T)).and (hξ k)).exists
    rw [← h1, ← h2, lam_comp]
  set S : Set I := g ⁻¹' {n₀} with hSdef
  have hS : Φ S ≠ 0 := by
    rw [hΦg g {n₀}, lam_singleton]
    exact hn₀
  -- the nested sets
  let T : ℕ → Set I := fun n => Nat.rec S (fun n Tn =>
      if Φ (Tn ∩ {x | x n = true}) ≠ 0 then Tn ∩ {x | x n = true}
      else Tn ∩ {x | x n = false}) n
  have Tsucc : ∀ n, T (n + 1) = if Φ (T n ∩ {x | x n = true}) ≠ 0 then T n ∩ {x | x n = true}
      else T n ∩ {x | x n = false} := fun n => rfl
  let xs : I := fun n => decide (Φ (T n ∩ {x | x n = true}) ≠ 0)
  have Tsucc' : ∀ n, T (n + 1) = T n ∩ {x | x n = xs n} := by
    intro n
    rw [Tsucc]
    by_cases h : Φ (T n ∩ {x | x n = true}) ≠ 0
    · have hx : xs n = true := by simp [xs, h]
      rw [if_pos h, hx]
    · have hx : xs n = false := by simpa [xs] using h
      rw [if_neg h, hx]
  have Tne : ∀ n, Φ (T n) ≠ 0 := by
    intro n
    induction n with
    | zero => exact hS
    | succ n ih =>
      rw [Tsucc]
      by_cases h : Φ (T n ∩ {x | x n = true}) ≠ 0
      · rw [if_pos h]; exact h
      · rw [if_neg h]
        push Not at h
        have hsp := hΦsplit (T n) {x | x n = true}
        rw [h, zero_add] at hsp
        have e : T n \ {x | x n = true} = T n ∩ {x | x n = false} := by
          ext x; simp
        rw [e] at hsp
        rw [← hsp]
        exact ih
  have Tanti : ∀ n, T (n + 1) ⊆ T n := fun n => by
    rw [Tsucc']; exact Set.inter_subset_left
  have Tanti' : ∀ m n, m ≤ n → T n ⊆ T m := by
    intro m n h
    induction h with
    | refl => exact subset_rfl
    | step h ih => exact (Tanti _).trans ih
  have Tleave : ∀ i, i ≠ xs → ∃ n, i ∉ T (n + 1) := by
    intro i hi
    obtain ⟨n, hn⟩ : ∃ n, i n ≠ xs n := by
      by_contra h
      push Not at h
      exact hi (funext h)
    refine ⟨n, fun h => ?_⟩
    rw [Tsucc'] at h
    exact hn h.2
  -- the level function
  let gs : I → ℕ := fun i => if h : i ≠ xs then Nat.find (Tleave i h) + 1 else 0
  set M : ℕ := (ξ gs).support.sup id with hM
  have hsupp : ∀ m ∈ (ξ gs).support, m ∉ {m : ℕ | M + 2 ≤ m} := by
    intro m hm hm2
    have : m ≤ M := Finset.le_sup (f := id) hm
    have hm2' : M + 2 ≤ m := hm2
    omega
  have hset : T (M + 1) \ {xs} = gs ⁻¹' {m : ℕ | M + 2 ≤ m} := by
    ext i
    constructor
    · rintro ⟨hiT, hix⟩
      have hix' : i ≠ xs := hix
      have hgs : gs i = Nat.find (Tleave i hix') + 1 := by simp [gs, hix']
      have hspec := Nat.find_spec (Tleave i hix')
      have hge : M + 1 ≤ Nat.find (Tleave i hix') := by
        by_contra hlt
        push Not at hlt
        exact hspec (Tanti' (Nat.find (Tleave i hix') + 1) (M + 1) (by omega) hiT)
      show M + 2 ≤ gs i
      rw [hgs]; omega
    · intro hi
      have hi' : M + 2 ≤ gs i := hi
      have hix : i ≠ xs := by
        intro h
        have : gs i = 0 := by simp [gs, h]
        omega
      have hgs : gs i = Nat.find (Tleave i hix) + 1 := by simp [gs, hix]
      have hlt : M < Nat.find (Tleave i hix) := by omega
      have hmin := Nat.find_min (Tleave i hix) hlt
      push Not at hmin
      exact ⟨hmin, hix⟩
  have h2 : Φ (T (M + 1) \ {xs}) = 0 := by
    rw [hset, hΦg gs, lam_eq_zero _ _ hsupp]
  have h1 : Φ (T (M + 1) ∩ {xs}) = 0 := by
    by_cases hx : xs ∈ T (M + 1)
    · have e : T (M + 1) ∩ {xs} = {xs} := Set.inter_eq_right.mpr (by simpa using hx)
      rw [e]; exact h0 xs
    · have e : T (M + 1) ∩ {xs} = ∅ := by
        ext i; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hi hix; rw [hix] at hi; exact hx hi
      rw [e]; exact hΦempty
  have h3 := hΦsplit (T (M + 1)) {xs}
  rw [h1, h2, add_zero] at h3
  exact Tne (M + 1) h3

/-- Only finitely many coordinates of the limit are nonzero. -/
theorem fin_ones (F : Filter V) [F.NeBot] (ξ : (I → ℕ) → (ℕ →₀ ZMod 2))
    (hξ : ∀ g, ∀ᶠ v in F, Finsupp.mapDomain g v = ξ g) :
    (Function.support fun i : I => ξ (chi {i}) 1).Finite := by
  classical
  by_contra hinf
  have hinf' : (Function.support fun i : I => ξ (chi {i}) 1).Infinite := hinf
  let s := hinf'.natEmbedding
  let g : I → ℕ := fun i => if h : ∃ n, ((s n : I)) = i then Classical.choose h + 1 else 0
  have hgs : ∀ N, g ⁻¹' {N + 1} = {((s N : I))} := by
    intro N
    ext i
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hi
      by_cases h : ∃ n, ((s n : I)) = i
      · have hg : g i = Classical.choose h + 1 := by simp [g, h]
        have hc := Classical.choose_spec h
        have : Classical.choose h = N := by omega
        rw [← hc, this]
      · have hg : g i = 0 := by simp [g, h]
        omega
    · intro hi
      have h : ∃ n, ((s n : I)) = i := ⟨N, hi.symm⟩
      have hg : g i = Classical.choose h + 1 := by simp [g, h]
      have hc := Classical.choose_spec h
      have : Classical.choose h = N := by
        apply s.injective
        apply Subtype.ext
        rw [hc, hi]
      rw [hg, this]
  set N : ℕ := (ξ g).support.sup id with hN
  have hz : ξ g (N + 1) = 0 := by
    by_contra h
    have hm : N + 1 ∈ (ξ g).support := Finsupp.mem_support_iff.mpr h
    have : N + 1 ≤ N := Finset.le_sup (f := id) hm
    omega
  obtain ⟨v, h1, h2⟩ := ((hξ g).and (hξ (chi {((s N : I))}))).exists
  have hne : ξ (chi {((s N : I))}) 1 ≠ 0 := (s N).2
  apply hne
  rw [← h2, ← lam_apply, ← hgs N, ← lam_comp, h1, lam_singleton, hz]

/-- Completeness. -/
theorem complete : @CompleteSpace V B.uniformSpace := by
  classical
  refine @CompleteSpace.mk V B.uniformSpace ?_
  intro F hF
  rw [B.cauchy_iff] at hF
  obtain ⟨hne, hC⟩ := hF
  haveI : F.NeBot := hne
  have hex : ∀ g : I → ℕ, ∃ w : ℕ →₀ ZMod 2, ∀ᶠ v in F, Finsupp.mapDomain g v = w := by
    intro g
    obtain ⟨M, hM, hMM⟩ := hC _ (U_mem_B g)
    obtain ⟨x, hx⟩ := hne.nonempty_of_mem hM
    refine ⟨Finsupp.mapDomain g x, Filter.mem_of_superset hM fun y hy => ?_⟩
    have h := hMM x hx y hy
    have h' : Finsupp.mapDomain.addMonoidHom g (y - x) = 0 := h
    rw [map_sub, sub_eq_zero] at h'
    exact h'
  choose ξ hξ using hex
  have hfin := fin_ones F ξ hξ
  set v₀ : V := Finsupp.ofSupportFinite (fun i => ξ (chi {i}) 1) hfin with hv₀
  have hv₀i : ∀ i, v₀ i = ξ (chi {i}) 1 := fun i => rfl
  have hkey := key (F.map fun v => v - v₀) (fun g => ξ g - Finsupp.mapDomain g v₀)
    (by
      intro g
      rw [Filter.eventually_map]
      filter_upwards [hξ g] with v hv
      have : Finsupp.mapDomain.addMonoidHom g (v - v₀) =
          Finsupp.mapDomain.addMonoidHom g v - Finsupp.mapDomain.addMonoidHom g v₀ := map_sub _ _ _
      rw [← hv]
      exact this)
    (by
      intro i
      rw [Finsupp.sub_apply, ← lam_apply, lam_singleton, hv₀i, sub_self])
  have hlim : ∀ g, ξ g = Finsupp.mapDomain g v₀ := fun g => sub_eq_zero.mp (hkey g)
  refine ⟨v₀, ?_⟩
  refine (B.nhds_hasBasis v₀).ge_iff.mpr ?_
  rintro _ ⟨g, rfl⟩
  filter_upwards [hξ g] with v hv
  refine ⟨v - v₀, ?_, by simp⟩
  show Finsupp.mapDomain.addMonoidHom g (v - v₀) = 0
  rw [map_sub, sub_eq_zero]
  show Finsupp.mapDomain g v = Finsupp.mapDomain g v₀
  rw [hv, hlim g]

/-- Every subgroup is closed. -/
theorem all_closed (H : AddSubgroup V) : @IsClosed V B.topology (H : Set V) := by
  classical
  letI : TopologicalSpace V := B.topology
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro v hv
  have hv' : v ∉ AddSubgroup.toZModSubmodule 2 H := hv
  obtain ⟨f, hfv, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv' inferInstance
  have hfH : ∀ y ∈ H, f y = 0 := by
    intro y hy
    have : f y ∈ (AddSubgroup.toZModSubmodule 2 H).map f := ⟨y, hy, rfl⟩
    rw [hf] at this
    exact (Submodule.mem_bot _).mp this
  set S : Set I := {i | f (Finsupp.single i 1) ≠ 0} with hS
  have hflam : (f : V →+ ZMod 2) = lam S := by
    apply Finsupp.addHom_ext
    intro i c
    rw [lam_single]
    show f (Finsupp.single i c) = _
    have hc : (Finsupp.single i c : V) = c • Finsupp.single i (1 : ZMod 2) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hc, map_smul, smul_eq_mul]
    by_cases hi : i ∈ S
    · have h1 : f (Finsupp.single i 1) = 1 := by
        have hne : f (Finsupp.single i 1) ≠ 0 := hi
        revert hne
        generalize f (Finsupp.single i 1) = z
        revert z
        decide
      rw [if_pos hi, h1, mul_one]
    · have h0 : f (Finsupp.single i 1) = 0 := by
        by_contra h; exact hi h
      rw [if_neg hi, h0, mul_zero]
  refine (B.nhds_hasBasis v).mem_iff.mpr ⟨_, U_mem_B (chi S), ?_⟩
  rintro _ ⟨u, hu, rfl⟩ hmem
  have hu' : Finsupp.mapDomain (chi S) u = 0 := hu
  have hfu : f u = 0 := by
    have : (f : V →+ ZMod 2) u = lam S u := by rw [hflam]
    have h2 : lam S u = 0 := by rw [lam_apply, hu']; rfl
    exact this.trans h2
  have : f (v + u) = 0 := hfH _ hmem
  rw [map_add, hfu, add_zero] at this
  exact hfv this

/-- No basic subgroup is trivial. -/
theorem U_nontrivial (g : I → ℕ) : ∃ u ∈ U g, u ≠ 0 := by
  classical
  have hninj : ¬ Function.Injective fun A : Set ℕ => g (fun n => decide (n ∈ A)) :=
    Function.cantor_injective _
  rw [Function.Injective] at hninj
  push Not at hninj
  obtain ⟨A, A', hgA, hne⟩ := hninj
  set i : I := fun n => decide (n ∈ A) with hi
  set j : I := fun n => decide (n ∈ A') with hj
  have hij : i ≠ j := by
    intro h
    apply hne
    ext n
    have := congrFun h n
    simpa [hi, hj] using this
  refine ⟨Finsupp.single i 1 + Finsupp.single j 1, ?_, ?_⟩
  · rw [mem_U, Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    have hg : g i = g j := hgA
    rw [hg, ← Finsupp.single_add]
    have : (1 : ZMod 2) + 1 = 0 := by decide
    rw [this, Finsupp.single_zero]
  · intro h
    have := DFunLike.congr_fun h i
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij] at this
    simp at this

theorem sol : type_of% @OMA.S_mo_377974.main := by
  classical
  letI t : TopologicalSpace V := B.topology
  haveI tg : IsTopologicalAddGroup V := B.isTopologicalAddGroup
  have hlin : ∀ s ∈ 𝓝 (0 : V), ∃ g : I → ℕ, IsOpen ((U g : AddSubgroup V) : Set V) ∧
      ((U g : AddSubgroup V) : Set V) ⊆ s := by
    intro s hs
    obtain ⟨W, ⟨g, rfl⟩, hsub⟩ := B.nhds_zero_hasBasis.mem_iff.mp hs
    exact ⟨g, AddSubgroup.isOpen_of_mem_nhds _ (B.mem_nhds_zero (U_mem_B g)), hsub⟩
  refine ⟨V, inferInstance, inferInstance, t, tg, complete, ?_, ?_, ?_, ?_, all_closed, ?_, ?_⟩
  · have h0 : IsClosed ({0} : Set V) := by
      have := all_closed ⊥
      simpa using this
    haveI := IsTopologicalAddGroup.t1Space V h0
    infer_instance
  · intro hd
    have h0 : ({0} : Set V) ∈ 𝓝 (0 : V) := (isOpen_discrete _).mem_nhds rfl
    obtain ⟨g, -, hsub⟩ := hlin _ h0
    obtain ⟨u, hu, hne⟩ := U_nontrivial g
    exact hne (hsub hu)
  · intro c
    have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases h01 c with rfl | rfl
    · simpa using (continuous_const : Continuous fun _ : V => (0 : V))
    · simp only [one_smul]
      exact continuous_id
  · intro s hs
    obtain ⟨g, ho, hsub⟩ := hlin s hs
    exact ⟨U g, ho, hsub⟩
  · intro s hs
    obtain ⟨g, ho, hsub⟩ := hlin s hs
    exact ⟨AddSubgroup.toZModSubmodule 2 (U g), ho, hsub⟩
  · intro W
    exact all_closed W.toAddSubgroup

end OMA.MO377974

theorem OMA.solution : type_of% @OMA.S_mo_377974.main := OMA.MO377974.sol
