import OMAStatements.S_mo_456823
import Mathlib

namespace OMA.P_mo_456823

open CategoryTheory OMA.S_mo_456823

private def encodeList : List Bool → ℕ
  | [] => 0
  | false :: l => 2 * encodeList l + 1
  | true :: l => 2 * encodeList l + 2

private lemma encodeList_injective : Function.Injective encodeList := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    cases l₂ with
    | nil => rfl
    | cons b t => cases b <;> simp [encodeList] at h
  | cons b₁ t₁ ih =>
    intro l₂ h
    cases l₂ with
    | nil => cases b₁ <;> simp [encodeList] at h
    | cons b₂ t₂ =>
      cases b₁ <;> cases b₂ <;> simp only [encodeList] at h
      · have : encodeList t₁ = encodeList t₂ := by omega
        rw [ih this]
      · omega
      · omega
      · have : encodeList t₁ = encodeList t₂ := by omega
        rw [ih this]

private noncomputable def branchVec (k : Type) [Field k] (g : ℕ → Bool) : ℕ → k :=
  fun n =>
    letI := Classical.dec (∃ m : ℕ, encodeList (List.ofFn (fun j : Fin m => g j)) = n)
    if ∃ m : ℕ, encodeList (List.ofFn (fun j : Fin m => g j)) = n then 1 else 0

private lemma branchVec_linearIndependent (k : Type) [Field k] :
    LinearIndependent k (branchVec k) := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum g₀ hg₀
  have hdiff : ∀ g ∈ s.erase g₀, ∃ d : ℕ, g d ≠ g₀ d := by
    intro g hg
    have hne : g ≠ g₀ := (Finset.mem_erase.mp hg).1
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  choose d hd using hdiff
  let M : ℕ := (s.erase g₀).attach.sup (fun x => d x.1 x.2) + 1
  let n₀ : ℕ := encodeList (List.ofFn (fun j : Fin M => g₀ j))
  have hval0 : branchVec k g₀ n₀ = 1 := by
    simp only [branchVec]
    rw [if_pos ⟨M, rfl⟩]
  have hval_other : ∀ g ∈ s, g ≠ g₀ → branchVec k g n₀ = 0 := by
    intro g hgs hne
    simp only [branchVec]
    rw [if_neg]
    rintro ⟨m, hm⟩
    have hlist : List.ofFn (fun j : Fin m => g j) = List.ofFn (fun j : Fin M => g₀ j) :=
      encodeList_injective hm
    have hlen : m = M := by
      have := congrArg List.length hlist
      simpa using this
    have hg_mem : g ∈ s.erase g₀ := Finset.mem_erase.mpr ⟨hne, hgs⟩
    have hd_lt : d g hg_mem < M := by
      have hle : d g hg_mem ≤ (s.erase g₀).attach.sup (fun x => d x.1 x.2) :=
        Finset.le_sup (f := fun x : { x // x ∈ s.erase g₀ } => d x.1 x.2)
          (Finset.mem_attach _ ⟨g, hg_mem⟩)
      omega
    have hd_lt' : d g hg_mem < m := hlen ▸ hd_lt
    have hget := congrArg (fun l => l[d g hg_mem]?) hlist
    rw [List.getElem?_ofFn, List.getElem?_ofFn, dif_pos hd_lt', dif_pos hd_lt] at hget
    exact hd g hg_mem (Option.some.inj hget)
  have heval := congrFun hsum n₀
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  rw [Finset.sum_eq_single g₀] at heval
  · rw [hval0, mul_one] at heval
    exact heval
  · intro g hgs hne
    rw [hval_other g hgs hne, mul_zero]
  · intro hnot
    exact absurd hg₀ hnot

private lemma not_countable_rank_seq (k : Type) [Field k] :
    ¬ (Module.rank k (ℕ → k) ≤ Cardinal.aleph0) := by
  intro hle
  have hli := (branchVec_linearIndependent k).cardinal_lift_le_rank
  simp only [Cardinal.lift_id] at hli
  have hmk : Cardinal.mk (ℕ → Bool) ≤ Cardinal.aleph0 := hli.trans hle
  have hlt : Cardinal.aleph0 < Cardinal.mk (ℕ → Bool) := by
    rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat]
    simp only [Cardinal.lift_id]
    exact Cardinal.cantor Cardinal.aleph0
  exact not_lt_of_ge hmk hlt

private noncomputable def basisElem (k : Type) [Field k] {ι : Type} [DecidableEq ι]
    (J : ι → Set ℝ) (i : ι) (h0 : (0 : ℝ) ∈ J i) :
    DirectSum ι (fun j => intervalFiber k (J j) 0) :=
  DirectSum.of (fun j => intervalFiber k (J j) 0) i ⟨1, by simp [intervalFiber, h0]⟩

private lemma webb_floor_neg_nat (m : ℕ) :
    -min ⌊(-(m : ℝ))⌋ 0 = (m : ℤ) := by
  have hfl : ⌊(-(m : ℝ))⌋ = -(m : ℤ) := by
    rw [show (-(m : ℝ)) = ((-(m : ℤ) : ℤ) : ℝ) by push_cast; ring]
    exact Int.floor_intCast (-(m : ℤ))
  rw [hfl]
  omega

private lemma webb_zero_top (k : Type) [Field k] :
    webbSubmodule k 0 = ⊤ := by
  ext f
  simp only [webbSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Submodule.mem_top, iff_true]
  intro n hn
  have hfl : ⌊(0 : ℝ)⌋ = 0 := Int.floor_zero
  rw [hfl] at hn
  omega

private lemma exists_neg_nat_not_mem (k : Type) [Field k] {ι : Type} [DecidableEq ι]
    (J : ι → Set ℝ) (hJ : ∀ i, Set.OrdConnected (J i))
    (e : webbModule k ≅ directSumIntervals k J hJ)
    (i : ι) (h0 : (0 : ℝ) ∈ J i) :
    ∃ m : ℕ, -(m : ℝ) ∉ J i := by
  by_contra hall
  push Not at hall
  let u : DirectSum ι (fun j => intervalFiber k (J j) 0) := basisElem k J i h0
  let w : webbSubmodule k 0 := (e.inv.app 0).hom u
  have hw0 : w.1 = 0 := by
    ext n
    let m : ℕ := n + 1
    have hm_le : -(m : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg m)
    let um : DirectSum ι (fun j => intervalFiber k (J j) (-(m : ℝ))) :=
      DirectSum.of (fun j => intervalFiber k (J j) (-(m : ℝ))) i
        ⟨1, by simp [intervalFiber, hall m]⟩
    have hmap_um : DirectSum.lmap (fun j => intervalMap k (J j) (-(m : ℝ)) 0) um = u := by
      simp only [um, u, basisElem, DirectSum.lmap_of]
      congr 1
      apply Subtype.ext
      simp [intervalMap, hall m, h0]
    have hnat : (e.inv.app 0).hom (DirectSum.lmap (fun j => intervalMap k (J j) (-(m : ℝ)) 0) um) =
        ((webbModule k).map (homOfLE hm_le)).hom ((e.inv.app (-(m : ℝ))).hom um) :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (e.inv.naturality (homOfLE hm_le))) um
    rw [hmap_um] at hnat
    have hwm : w = ((webbModule k).map (homOfLE hm_le)).hom ((e.inv.app (-(m : ℝ))).hom um) :=
      hnat
    have hmem := ((e.inv.app (-(m : ℝ))).hom um).2
    have hval : w.1 n = ((e.inv.app (-(m : ℝ))).hom um).1 n := by
      rw [hwm]
      rfl
    rw [hval]
    apply hmem n
    rw [webb_floor_neg_nat m]
    omega
  have hw_eq : w = 0 := Subtype.ext hw0
  have hu0 : u = 0 := by
    have hinv : (e.hom.app 0).hom ((e.inv.app 0).hom u) = u :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (e.inv_hom_id_app 0)) u
    change (e.hom.app 0).hom w = u at hinv
    rw [hw_eq] at hinv
    have hz : (e.hom.app 0).hom (0 : webbSubmodule k 0) = 0 := map_zero (e.hom.app 0).hom
    rw [hz] at hinv
    exact hinv.symm
  have h1 : ((u i) : k) = 0 := by rw [hu0]; simp
  have h2 : ((u i) : k) = 1 := by simp [u, basisElem]
  rw [h2] at h1
  exact one_ne_zero h1

private lemma finite_omitting_neg_nat (k : Type) [Field k] {ι : Type} [DecidableEq ι]
    (J : ι → Set ℝ) (hJ : ∀ i, Set.OrdConnected (J i))
    (e : webbModule k ≅ directSumIntervals k J hJ) (m : ℕ) :
    Set.Finite { i : ι | (0 : ℝ) ∈ J i ∧ -(m : ℝ) ∉ J i } := by
  let S := { i : ι | (0 : ℝ) ∈ J i ∧ -(m : ℝ) ∉ J i }
  let proj : webbSubmodule k 0 →ₗ[k] (Fin m → k) :=
    { toFun := fun f j => f.1 j.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let φ : DirectSum ι (fun j => intervalFiber k (J j) 0) →ₗ[k] (Fin m → k) :=
    proj.comp (e.inv.app 0).hom
  have hli : LinearIndependent k (fun x : S => φ (basisElem k J x.1 x.2.1)) := by
    rw [linearIndependent_iff']
    intro F c hsum x hxF
    let z : DirectSum ι (fun j => intervalFiber k (J j) 0) :=
      ∑ y ∈ F, c y • basisElem k J y.1 y.2.1
    have hker : φ z = 0 := by
      simp only [z, map_sum, map_smul]
      exact hsum
    have hz_mem : ((e.inv.app 0).hom z).1 ∈ webbSubmodule k (-(m : ℝ)) := by
      intro n hn
      rw [webb_floor_neg_nat m] at hn
      have hn' : n < m := by omega
      exact congrFun hker ⟨n, hn'⟩
    let w' : webbSubmodule k (-(m : ℝ)) := ⟨((e.inv.app 0).hom z).1, hz_mem⟩
    have hm_le : -(m : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg m)
    have hw'_map : ((webbModule k).map (homOfLE hm_le)).hom w' = (e.inv.app 0).hom z := by
      apply Subtype.ext
      rfl
    have hnat : (e.hom.app 0).hom (((webbModule k).map (homOfLE hm_le)).hom w') =
        DirectSum.lmap (fun j => intervalMap k (J j) (-(m : ℝ)) 0)
          ((e.hom.app (-(m : ℝ))).hom w') :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (e.hom.naturality (homOfLE hm_le))) w'
    rw [hw'_map] at hnat
    have heid : (e.hom.app 0).hom ((e.inv.app 0).hom z) = z :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (e.inv_hom_id_app 0)) z
    rw [heid] at hnat
    let v : DirectSum ι (fun j => intervalFiber k (J j) (-(m : ℝ))) :=
      (e.hom.app (-(m : ℝ))).hom w'
    have hz_eq : z = DirectSum.lmap (fun j => intervalMap k (J j) (-(m : ℝ)) 0) v := hnat
    have hcomp_eq : (z x.1).1 =
        (DirectSum.lmap (fun j => intervalMap k (J j) (-(m : ℝ)) 0) v x.1).1 := by
      rw [hz_eq]
    have hlhs : (z x.1).1 = c x := by
      simp only [z, DirectSum.sum_apply, DirectSum.smul_apply, Submodule.coe_sum,
        Submodule.coe_smul_of_tower, smul_eq_mul]
      rw [Finset.sum_eq_single x]
      · simp [basisElem]
      · intro y _ hyx
        have hyx' : y.1 ≠ x.1 := fun h => hyx (Subtype.ext h)
        have hzero : basisElem k J y.1 y.2.1 x.1 = 0 :=
          DirectSum.of_eq_of_ne y.1 x.1 _ hyx'.symm
        rw [hzero]
        simp
      · intro hnot
        exact absurd hxF hnot
    have hrhs : (DirectSum.lmap (fun j => intervalMap k (J j) (-(m : ℝ)) 0) v x.1).1 = 0 := by
      have hnot : -(m : ℝ) ∉ J x.1 := x.2.2
      change (intervalMap k (J x.1) (-(m : ℝ)) 0 (v x.1)).1 = 0
      simp [intervalMap, hnot]
    rw [hlhs, hrhs] at hcomp_eq
    exact hcomp_eq
  have hmk : Cardinal.mk S ≤ Module.rank k (Fin m → k) := by
    simpa only [Cardinal.lift_id] using hli.cardinal_lift_le_rank
  have hlt : Cardinal.mk S < Cardinal.aleph0 := by
    rw [rank_fin_fun] at hmk
    exact lt_of_le_of_lt hmk (Cardinal.natCast_lt_aleph0)
  have : Finite S := Cardinal.lt_aleph0_iff_finite.mp hlt
  exact Set.toFinite S

end OMA.P_mo_456823

theorem OMA.solution : type_of% @OMA.S_mo_456823.main := by
  open CategoryTheory OMA.S_mo_456823 OMA.P_mo_456823 in
  classical
  intro k _ h
  rcases h with ⟨ι, J, hJ, ⟨e⟩⟩
  let I₀ : Set ι := { i : ι | (0 : ℝ) ∈ J i }
  have hI₀_eq : I₀ = ⋃ m : ℕ, { i : ι | (0 : ℝ) ∈ J i ∧ -(m : ℝ) ∉ J i } := by
    ext i
    simp only [I₀, Set.mem_iUnion]
    constructor
    · intro h0
      obtain ⟨m, hm⟩ := OMA.P_mo_456823.exists_neg_nat_not_mem k J hJ e i h0
      exact ⟨m, h0, hm⟩
    · rintro ⟨_, h0, _⟩
      exact h0
  have hI₀_cnt : I₀.Countable := by
    rw [hI₀_eq]
    exact Set.countable_iUnion fun m =>
      (OMA.P_mo_456823.finite_omitting_neg_nat k J hJ e m).countable
  have : Countable I₀ := hI₀_cnt.to_subtype
  have hspan : Submodule.span k (Set.range (fun x : I₀ =>
      OMA.P_mo_456823.basisElem k J x.1 x.2)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    refine DirectSum.induction_on x (Submodule.zero_mem _) (fun i v => ?_)
      (fun u w hu hw => Submodule.add_mem _ hu hw)
    by_cases h0 : (0 : ℝ) ∈ J i
    · have hv : DirectSum.of (fun j => intervalFiber k (J j) 0) i v =
          v.1 • OMA.P_mo_456823.basisElem k J i h0 := by
        ext j
        by_cases hji : j = i
        · subst hji
          rw [DirectSum.of_eq_same, DirectSum.smul_apply, OMA.P_mo_456823.basisElem,
            DirectSum.of_eq_same]
          simp
        · rw [DirectSum.smul_apply, DirectSum.of_eq_of_ne i j _ hji,
            OMA.P_mo_456823.basisElem, DirectSum.of_eq_of_ne i j _ hji, smul_zero]
      rw [hv]
      exact Submodule.smul_mem _ v.1 (Submodule.subset_span ⟨⟨i, h0⟩, rfl⟩)
    · have hv0 : v = 0 := by
        apply Subtype.ext
        let a : k := v.1
        have hmem : a ∈ intervalFiber k (J i) 0 := v.2
        dsimp only [intervalFiber] at hmem
        rw [if_neg h0] at hmem
        exact hmem
      rw [hv0, map_zero]
      exact Submodule.zero_mem _
  have hrank_ds : Module.rank k (DirectSum ι (fun j => intervalFiber k (J j) 0)) ≤
      Cardinal.aleph0 := by
    have h1 := rank_span_le (R := k) (Set.range (fun x : I₀ =>
      OMA.P_mo_456823.basisElem k J x.1 x.2))
    rw [hspan, rank_top] at h1
    have h2 : Cardinal.mk (Set.range (fun x : I₀ =>
        OMA.P_mo_456823.basisElem k J x.1 x.2)) ≤ Cardinal.mk I₀ :=
      Cardinal.mk_range_le
    have h3 : Cardinal.mk I₀ ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
    exact h1.trans (h2.trans h3)
  let eqv1 : (ℕ → k) ≃ₗ[k] webbSubmodule k 0 :=
    (Submodule.topEquiv.symm).trans
      (LinearEquiv.ofEq ⊤ (webbSubmodule k 0) (OMA.P_mo_456823.webb_zero_top k).symm)
  let eqv2 : webbSubmodule k 0 ≃ₗ[k] DirectSum ι (fun j => intervalFiber k (J j) 0) :=
    (e.app 0).toLinearEquiv
  have hrank_seq : Module.rank k (ℕ → k) ≤ Cardinal.aleph0 := by
    rw [(eqv1.trans eqv2).rank_eq]
    exact hrank_ds
  exact OMA.P_mo_456823.not_countable_rank_seq k hrank_seq
