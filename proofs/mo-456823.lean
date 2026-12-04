import OMAStatements.S_mo_456823

namespace OMA.X_mo_456823
open CategoryTheory OMA.S_mo_456823

variable {k : Type} [Field k]

lemma mem_webb_zero (f : ℕ → k) : f ∈ webbSubmodule k 0 := by
  intro n hn
  simp at hn
  omega

lemma webb_zero_top : webbSubmodule k 0 = ⊤ :=
  eq_top_iff.2 (fun f _ => mem_webb_zero f)

lemma mem_webb_neg (m : ℕ) (f : ℕ → k) :
    f ∈ webbSubmodule k (-(m:ℝ)) ↔ ∀ n : ℕ, n < m → f n = 0 := by
  have h1 : ⌊(-(m:ℝ))⌋ = -(m:ℤ) := by
    rw [show (-(m:ℝ)) = ((-(m:ℤ) : ℤ) : ℝ) by push_cast; ring]
    exact Int.floor_intCast _
  have h2 : min (-(m:ℤ)) 0 = -(m:ℤ) := min_eq_left (by omega)
  show (∀ n : ℕ, (n : ℤ) < -min ⌊(-(m:ℝ))⌋ 0 → f n = 0) ↔ _
  rw [h1, h2, neg_neg]
  exact ⟨fun h n hn => h n (by exact_mod_cast hn), fun h n hn => h n (by exact_mod_cast hn)⟩

variable {ι : Type} (J : ι → Set ℝ) (hJ : ∀ i, Set.OrdConnected (J i))

noncomputable def unit (t : ℝ) (i : ι) : intervalFiber k (J i) t := by
  classical
  exact if h : t ∈ J i then ⟨1, by simp [intervalFiber, h]⟩ else 0

lemma fiber_zero (t : ℝ) (i : ι) (h : t ∉ J i) (v : intervalFiber k (J i) t) : v.1 = 0 := by
  let a : k := v.1
  have hmem : a ∈ intervalFiber k (J i) t := v.2
  dsimp only [intervalFiber] at hmem
  rw [if_neg h] at hmem
  exact hmem

lemma unit_val (t : ℝ) (i : ι) (h : t ∈ J i) : (unit (k := k) J t i).1 = 1 := by
  simp [unit, h]

lemma unit_out (t : ℝ) (i : ι) (h : t ∉ J i) : unit (k := k) J t i = 0 := by
  simp [unit, h]

lemma fiber_eq (t : ℝ) (i : ι) (v : intervalFiber k (J i) t) : v = v.1 • unit J t i := by
  apply Subtype.ext
  by_cases h : t ∈ J i
  · simp [unit_val J t i h]
  · simp [fiber_zero J t i h v]

lemma map_zero_comp {s t : ℝ} (hst : s ≤ t) (y : (directSumIntervals k J hJ).obj s) (i : ι)
    (hs : s ∉ J i) : (DirectSum.component k ι (fun i => intervalFiber k (J i) t) i
      (((directSumIntervals k J hJ).map (homOfLE hst)).hom y)).1 = 0 := by
  have key : ∀ z : DirectSum ι (fun i => intervalFiber k (J i) s),
      (DirectSum.lmap (fun i => intervalMap k (J i) s t) z i).1 = 0 := by
    intro z
    rw [DirectSum.lmap_apply]
    by_cases ht : t ∈ J i
    · simp [intervalMap, hs, ht]
    · simp [intervalMap, hs, ht]
  exact key y

lemma map_unit [DecidableEq ι] {s t : ℝ} (hst : s ≤ t) (i : ι) (hs : s ∈ J i) (ht : t ∈ J i) :
    ((directSumIntervals k J hJ).map (homOfLE hst)).hom (DirectSum.lof k ι _ i (unit J s i)) =
      DirectSum.lof k ι _ i (unit J t i) := by
  change DirectSum.lmap _ _ = _
  rw [DirectSum.lmap_lof]
  congr 1
  apply Subtype.ext
  simp [intervalMap, unit, hs, ht]


theorem main' (k : Type) [Field k] :
    ¬ ∃ (ι : Type) (J : ι → Set ℝ) (hJ : ∀ i, Set.OrdConnected (J i)),
        Nonempty (webbModule k ≅ directSumIntervals k J hJ) := by
  classical
  rintro ⟨ι, J, hJ, ⟨e⟩⟩
  let DS : ℝ → Type := fun t => DirectSum ι (fun i => intervalFiber k (J i) t)
  let φ : webbSubmodule k 0 →ₗ[k] DS 0 := (e.hom.app 0).hom
  let ψ : DS 0 →ₗ[k] webbSubmodule k 0 := (e.inv.app 0).hom
  have φψ : ∀ y, φ (ψ y) = y := fun y => by
    show ((e.inv.app 0 ≫ e.hom.app 0).hom y) = y
    rw [e.inv_hom_id_app]
    rfl
  have ψφ : ∀ x, ψ (φ x) = x := fun x => by
    show ((e.hom.app 0 ≫ e.inv.app 0).hom x) = x
    rw [e.hom_inv_id_app]
    rfl
  let g : ι → webbSubmodule k 0 := fun i => ψ (DirectSum.lof k ι _ i (unit J 0 i))
  have hg : ∀ i, φ (g i) = DirectSum.lof k ι _ i (unit J 0 i) := fun i => φψ _
  -- vanishing
  have vanish : ∀ (m : ℕ) (x : webbSubmodule k 0), (∀ n : ℕ, n < m → x.1 n = 0) →
      ∀ i, -(m:ℝ) ∉ J i → (DirectSum.component k ι (fun i => intervalFiber k (J i) 0) i (φ x)).1 = 0 := by
    intro m x hx i hi
    have hle : -(m:ℝ) ≤ 0 := by simp
    let x' : webbSubmodule k (-(m:ℝ)) := ⟨x.1, (mem_webb_neg m _).2 hx⟩
    have hnat := congrArg (fun f => ModuleCat.Hom.hom f x') (e.hom.naturality (homOfLE hle))
    simp only [ModuleCat.hom_comp] at hnat
    have hx' : ((webbModule k).map (homOfLE hle)).hom x' = x := Subtype.ext rfl
    erw [LinearMap.comp_apply, LinearMap.comp_apply, hx'] at hnat
    change φ x = _ at hnat
    rw [hnat]
    exact map_zero_comp J hJ hle _ i hi
  have partA : ∀ i, 0 ∈ J i → ∃ m : ℕ, -(m:ℝ) ∉ J i := by
    intro i h0
    by_contra hcon
    push_neg at hcon
    have hz : ∀ n : ℕ, (g i).1 n = 0 := by
      intro n
      have hm := hcon (n+1)
      have hle : -((n+1 : ℕ):ℝ) ≤ 0 := by simp only [Left.neg_nonpos_iff]; positivity
      let ym : DS (-((n+1:ℕ):ℝ)) := DirectSum.lof k ι _ i (unit (k := k) J _ i)
      have hmap := map_unit (k := k) J hJ hle i hm h0
      have hnat := congrArg (fun f => ModuleCat.Hom.hom f ym) (e.inv.naturality (homOfLE hle))
      simp only [ModuleCat.hom_comp] at hnat
      erw [LinearMap.comp_apply, LinearMap.comp_apply, hmap] at hnat
      have hmem := ((e.inv.app (-((n+1:ℕ):ℝ))).hom ym).2
      have : (g i).1 = ((e.inv.app _).hom ym).1 := congrArg Subtype.val hnat
      rw [this]
      exact (mem_webb_neg (n+1) _).1 hmem n (Nat.lt_succ_self n)
    have hg0 : g i = 0 := Subtype.ext (funext hz)
    have h1 := hg i
    rw [hg0] at h1
    rw [map_zero] at h1
    have h3 := congrArg (fun y => (DirectSum.component k ι (fun i => intervalFiber k (J i) 0) i y).1) h1
    simp [unit_val J 0 i h0] at h3
  have partB : ∀ m : ℕ, Set.Finite {i | 0 ∈ J i ∧ -(m:ℝ) ∉ J i} := by
    intro m
    let v : {i | 0 ∈ J i ∧ -(m:ℝ) ∉ J i} → (Fin m → k) := fun i j => (g i.1).1 j
    have hli : LinearIndependent k v := by
      rw [linearIndependent_iff']
      intro s c hsum i hi
      let z : webbSubmodule k 0 := ∑ j ∈ s, c j • g j.1
      have hz : ∀ n : ℕ, n < m → z.1 n = 0 := by
        intro n hn
        have := congrFun hsum ⟨n, hn⟩
        simpa [z, v, Finset.sum_apply, Submodule.coe_sum] using this
      have h1 := vanish m z hz i.1 i.2.2
      have hφz : φ z = ∑ j ∈ s, c j • DirectSum.lof k ι _ j.1 (unit J 0 j.1) := by
        rw [← Finset.sum_congr rfl (fun j _ => by rw [← hg j.1])]
        simp only [z, map_sum, map_smul]
      rw [hφz, map_sum, Submodule.coe_sum, Finset.sum_eq_single i] at h1
      · simpa [unit_val J 0 i.1 i.2.1] using h1
      · intro j _ hji
        have hne : j.1 ≠ i.1 := fun h => hji (Subtype.ext h)
        rw [map_smul, DirectSum.component.of, dif_neg hne]
        simp
      · intro h; exact absurd hi h
    exact Set.finite_coe_iff.mp hli.finite
  have hS : Set.Countable {i | 0 ∈ J i} := by
    have : {i | 0 ∈ J i} ⊆ ⋃ m : ℕ, {i | 0 ∈ J i ∧ -(m:ℝ) ∉ J i} := by
      intro i hi
      obtain ⟨m, hm⟩ := partA i hi
      exact Set.mem_iUnion.2 ⟨m, hi, hm⟩
    exact (Set.countable_iUnion fun m => (partB m).countable).mono this
  have hrange : Set.Countable (Set.range g) := by
    apply ((hS.image g).insert 0).mono
    rintro _ ⟨i, rfl⟩
    by_cases h : 0 ∈ J i
    · exact Or.inr ⟨i, h, rfl⟩
    · left
      show ψ _ = 0
      rw [unit_out J 0 i h, map_zero, map_zero]
  have hspan : Submodule.span k (Set.range g) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [← ψφ x, ← DirectSum.sum_support_of (φ x)]
    rw [map_sum]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    rw [← DirectSum.lof_eq_of k, fiber_eq J 0 i ((φ x) i), map_smul, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h1 : Module.rank k (webbSubmodule k 0) ≤ Cardinal.aleph0 := by
    rw [← rank_top (R := k) (M := webbSubmodule k 0), ← (LinearEquiv.ofEq _ _ hspan).rank_eq]
    exact (rank_span_le _).trans (Cardinal.mk_le_aleph0_iff.2 hrange.to_subtype)
  have h2 : Module.rank k (webbSubmodule k 0) = Module.rank k (ℕ → k) :=
    (LinearEquiv.ofTop _ webb_zero_top).rank_eq
  rw [h2, rank_fun_infinite] at h1
  have h3 : Cardinal.aleph0 < Cardinal.mk (ℕ → k) := by
    calc Cardinal.aleph0 < 2 ^ Cardinal.aleph0 := Cardinal.cantor _
      _ ≤ Cardinal.mk k ^ Cardinal.mk ℕ := by
          rw [Cardinal.mk_nat]
          exact Cardinal.power_le_power_right (Cardinal.two_le_iff.2 ⟨0, 1, zero_ne_one⟩)
      _ = Cardinal.mk (ℕ → k) := Cardinal.power_def _ _
  exact absurd h1 (not_le.2 h3)

end OMA.X_mo_456823

theorem OMA.solution : type_of% @OMA.S_mo_456823.main := by
  intro k _
  exact OMA.X_mo_456823.main' k
