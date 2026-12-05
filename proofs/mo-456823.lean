import OMAStatements.S_mo_456823
import Mathlib

namespace OMA.S_mo_456823.Aux

open OMA.S_mo_456823

lemma fiber_top {k : Type} [Field k] {J : Set ℝ} {t : ℝ} (h : t ∈ J) :
    intervalFiber k J t = ⊤ := by
  simp [intervalFiber, h]

lemma fiber_bot {k : Type} [Field k] {J : Set ℝ} {t : ℝ} (h : t ∉ J) :
    intervalFiber k J t = ⊥ := by
  simp [intervalFiber, h]

lemma fiber_eq_zero {k : Type} [Field k] {J : Set ℝ} {t : ℝ} (h : t ∉ J)
    (x : intervalFiber k J t) : x = 0 := by
  let a : k := x.1
  have h2 : a ∈ intervalFiber k J t := x.2
  rw [fiber_bot h] at h2
  exact Subtype.ext ((Submodule.mem_bot k).1 h2)

def one' {k : Type} [Field k] {J : Set ℝ} {t : ℝ} (h : t ∈ J) : intervalFiber k J t :=
  ⟨1, by rw [fiber_top h]; trivial⟩

lemma one'_val {k : Type} [Field k] {J : Set ℝ} {t : ℝ} (h : t ∈ J) :
    (one' (k := k) h).1 = 1 := rfl

lemma intervalMap_zero {k : Type} [Field k] {J : Set ℝ} {s t : ℝ} (hs : s ∉ J) :
    intervalMap k J s t = 0 := by
  simp [intervalMap, hs]

lemma intervalMap_one {k : Type} [Field k] {J : Set ℝ} {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    intervalMap k J s t (one' hs) = one' ht := by
  simp [intervalMap, hs, ht, one']

lemma mem_webb_neg {k : Type} [Field k] (m : ℕ) (x : ℕ → k) :
    x ∈ webbSubmodule k (-(m : ℝ)) ↔ ∀ n < m, x n = 0 := by
  have h1 : ⌊(-(m : ℝ))⌋ = -(m : ℤ) := by
    rw [Int.floor_neg]; simp
  have h2 : -min (-(m : ℤ)) 0 = (m : ℤ) := by
    rw [min_eq_left (by simp)]; simp
  constructor
  · intro h n hn
    refine h n ?_
    rw [h1, h2]; exact_mod_cast hn
  · intro h n hn
    rw [h1, h2] at hn
    exact h n (by exact_mod_cast hn)

lemma webb_zero {k : Type} [Field k] : webbSubmodule k 0 = ⊤ := by
  ext x
  simp only [Submodule.mem_top, iff_true]
  intro n hn
  simp at hn
  omega

abbrev D (k : Type) [Field k] {ι : Type} (J : ι → Set ℝ) (t : ℝ) : Type :=
  DirectSum ι (fun i => intervalFiber k (J i) t)

structure Data (k : Type) [Field k] {ι : Type} (J : ι → Set ℝ) where
  f : ∀ t, webbSubmodule k t →ₗ[k] D k J t
  g : ∀ t, D k J t →ₗ[k] webbSubmodule k t
  fg : ∀ t x, f t (g t x) = x
  gf : ∀ t x, g t (f t x) = x
  nat : ∀ s t, s ≤ t → ∀ (x : webbSubmodule k s) (y : webbSubmodule k t), y.1 = x.1 →
    f t y = DirectSum.lmap (fun i => intervalMap k (J i) s t) (f s x)

lemma stepL {k : Type} [Field k] {ι : Type} {J : ι → Set ℝ} (d : Data k J)
    (m : ℕ) (z : D k J 0) (hz : ∀ n < m, (d.g 0 z).1 n = 0) (i : ι)
    (hi : -(m : ℝ) ∉ J i) : z i = 0 := by
  let w : webbSubmodule k (-(m : ℝ)) := ⟨(d.g 0 z).1, (mem_webb_neg m _).2 hz⟩
  have h1 := d.nat (-(m : ℝ)) 0 (by simp) w (d.g 0 z) rfl
  rw [d.fg] at h1
  rw [h1, DirectSum.lmap_apply, intervalMap_zero hi]
  rfl

lemma stepL' {k : Type} [Field k] {ι : Type} [DecidableEq ι] {J : ι → Set ℝ} (d : Data k J)
    (m : ℕ) (i : ι) (h0 : (0 : ℝ) ∈ J i) (hm : -(m : ℝ) ∈ J i) :
    ∀ n < m, (d.g 0 (DirectSum.of (fun i => intervalFiber k (J i) 0) i (one' h0))).1 n = 0 := by
  let y : D k J (-(m : ℝ)) := DirectSum.of (fun i => intervalFiber k (J i) (-(m : ℝ))) i (one' hm)
  let w := d.g (-(m : ℝ)) y
  have hw0 : w.1 ∈ webbSubmodule k 0 := by rw [webb_zero]; trivial
  have h1 := d.nat (-(m : ℝ)) 0 (by simp) w ⟨w.1, hw0⟩ rfl
  have h2 : d.f (-(m : ℝ)) w = y := d.fg _ y
  rw [h2, DirectSum.lmap_of, intervalMap_one hm h0] at h1
  rw [← h1, d.gf]
  exact (mem_webb_neg m _).1 w.2

lemma stepA {k : Type} [Field k] {ι : Type} [DecidableEq ι] {J : ι → Set ℝ} (d : Data k J)
    (i : ι) (h0 : (0 : ℝ) ∈ J i) : ∃ m : ℕ, -(m : ℝ) ∉ J i := by
  by_contra hcon0
  have hcon : ∀ m : ℕ, -(m : ℝ) ∈ J i := fun m => by_contra fun h => hcon0 ⟨m, h⟩
  have hx : d.g 0 (DirectSum.of (fun i => intervalFiber k (J i) 0) i (one' h0)) = 0 := by
    apply Subtype.ext
    funext n
    exact stepL' d (n + 1) i h0 (hcon (n + 1)) n (Nat.lt_succ_self n)
  have h3 := d.fg 0 (DirectSum.of (fun i => intervalFiber k (J i) 0) i (one' h0))
  rw [hx, map_zero] at h3
  have h4 := congrArg (fun z : D k J 0 => (z i).1) h3
  simp only [DirectSum.of_eq_same] at h4
  exact zero_ne_one h4

noncomputable def restr (k : Type) [Field k] (m : ℕ) : webbSubmodule k 0 →ₗ[k] (Fin m → k) :=
  (LinearMap.funLeft k k (Fin.val : Fin m → ℕ)).comp (webbSubmodule k 0).subtype

lemma restr_apply {k : Type} [Field k] (m : ℕ) (x : webbSubmodule k 0) (j : Fin m) :
    restr k m x j = x.1 j.1 := rfl

noncomputable def coord (k : Type) [Field k] {ι : Type} [DecidableEq ι] (J : ι → Set ℝ) (i : ι) :
    D k J 0 →ₗ[k] k :=
  (intervalFiber k (J i) 0).subtype.comp
    (DirectSum.component k ι (fun i => intervalFiber k (J i) 0) i)

lemma coord_apply {k : Type} [Field k] {ι : Type} [DecidableEq ι] (J : ι → Set ℝ) (i : ι)
    (x : D k J 0) : coord k J i x = (x i).1 := rfl

lemma stepB {k : Type} [Field k] {ι : Type} [DecidableEq ι] {J : ι → Set ℝ} (d : Data k J)
    (m : ℕ) : Set.Finite {i : ι | (0 : ℝ) ∈ J i ∧ -(m : ℝ) ∉ J i} := by
  let A : Set ι := {i : ι | (0 : ℝ) ∈ J i ∧ -(m : ℝ) ∉ J i}
  let e : A → D k J 0 := fun i =>
    DirectSum.of (fun i => intervalFiber k (J i) 0) i.1 (one' i.2.1)
  let v : A → (Fin m → k) := fun i => restr k m (d.g 0 (e i))
  have hv : LinearIndependent k v := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    let z : D k J 0 := ∑ j ∈ s, c j • e j
    have hz : restr k m (d.g 0 z) = 0 := by
      simp only [z, map_sum, map_smul]
      exact hc
    have hz' : ∀ n < m, (d.g 0 z).1 n = 0 := fun n hn => congrFun hz ⟨n, hn⟩
    have h1 := stepL d m z hz' i.1 i.2.2
    have h2 : coord k J i.1 z = c i := by
      simp only [z, map_sum, map_smul]
      rw [Finset.sum_eq_single i]
      · have h3 : coord k J i.1 (e i) = 1 := by
          rw [coord_apply]
          simp only [e, DirectSum.of_eq_same]
          rfl
        rw [h3]; simp
      · intro j _ hji
        have hne : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
        have h3 : coord k J i.1 (e j) = 0 := by
          rw [coord_apply]
          simp only [e]
          rw [DirectSum.of_eq_of_ne _ _ _ hne]
          rfl
        rw [h3]; simp
      · intro h; exact absurd hi h
    rw [coord_apply, h1] at h2
    exact h2.symm
  have hfin : Finite A := hv.finite
  exact Set.toFinite A

lemma countableA {k : Type} [Field k] {ι : Type} [DecidableEq ι] {J : ι → Set ℝ}
    (d : Data k J) : Set.Countable {i : ι | (0 : ℝ) ∈ J i} := by
  have hsub : {i : ι | (0 : ℝ) ∈ J i} ⊆
      ⋃ m : ℕ, {i : ι | (0 : ℝ) ∈ J i ∧ -(m : ℝ) ∉ J i} := by
    intro i hi
    obtain ⟨m, hm⟩ := stepA d i hi
    exact Set.mem_iUnion.2 ⟨m, hi, hm⟩
  exact (Set.countable_iUnion fun m => (stepB d m).countable).mono hsub

lemma rank_le {k : Type} [Field k] {ι : Type} [DecidableEq ι] {J : ι → Set ℝ}
    (d : Data k J) : Module.rank k (D k J 0) ≤ Cardinal.aleph0 := by
  let A : Set ι := {i : ι | (0 : ℝ) ∈ J i}
  let S : Set (D k J 0) := Set.range (fun i : A =>
    DirectSum.of (fun i => intervalFiber k (J i) 0) i.1 (one' i.2))
  have hS : S.Countable := by
    have : Countable A := (countableA d).to_subtype
    exact Set.countable_range _
  have key : ∀ x : D k J 0, x ∈ Submodule.span k S := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => exact Submodule.zero_mem _
    | of i x =>
      by_cases h0 : (0 : ℝ) ∈ J i
      · have hx : DirectSum.of (fun i => intervalFiber k (J i) 0) i x =
            x.1 • DirectSum.of (fun i => intervalFiber k (J i) 0) i (one' h0) := by
          rw [← DirectSum.of_smul]
          congr 1
          apply Subtype.ext
          simp [one'_val]
        rw [hx]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, h0⟩, rfl⟩)
      · rw [fiber_eq_zero h0 x, map_zero]
        exact Submodule.zero_mem _
    | add x y hx hy => exact Submodule.add_mem _ hx hy
  have hspan : Submodule.span k S = ⊤ := eq_top_iff.2 fun x _ => key x
  calc Module.rank k (D k J 0) = Module.rank k (⊤ : Submodule k (D k J 0)) :=
        (rank_top k (D k J 0)).symm
    _ = Module.rank k (Submodule.span k S) := by rw [hspan]
    _ ≤ Cardinal.mk S := rank_span_le S
    _ ≤ Cardinal.aleph0 := Cardinal.le_aleph0_iff_set_countable.2 hS

lemma final {k : Type} [Field k] {ι : Type} [DecidableEq ι] {J : ι → Set ℝ}
    (d : Data k J) : False := by
  have e1 : webbSubmodule k 0 ≃ₗ[k] D k J 0 :=
    LinearEquiv.ofLinearMap (d.f 0) (d.g 0) (LinearMap.ext (d.fg 0)) (LinearMap.ext (d.gf 0))
  have e2 : webbSubmodule k 0 ≃ₗ[k] (ℕ → k) := LinearEquiv.ofTop _ webb_zero
  have h1 : Module.rank k (ℕ → k) = Module.rank k (D k J 0) :=
    e2.rank_eq.symm.trans e1.rank_eq
  have h2 : Module.rank k (ℕ → k) = Cardinal.mk (ℕ → k) := rank_fun_infinite
  have h3 : Cardinal.aleph0 < Cardinal.mk (ℕ → k) := by
    rw [← Cardinal.power_def, Cardinal.mk_nat]
    calc Cardinal.aleph0 < 2 ^ Cardinal.aleph0 := Cardinal.cantor _
      _ ≤ Cardinal.mk k ^ Cardinal.aleph0 :=
        Cardinal.power_le_power_right (Cardinal.two_le_iff.2 ⟨0, 1, zero_ne_one⟩)
  have h4 := rank_le d
  rw [← h1, h2] at h4
  exact absurd h3 (not_lt.2 h4)

end OMA.S_mo_456823.Aux

theorem OMA.solution : type_of% @OMA.S_mo_456823.main := by
  intro k _ ⟨ι, J, hJ, ⟨φ⟩⟩
  classical
  refine OMA.S_mo_456823.Aux.final (k := k) (J := J)
    { f := fun t => (φ.hom.app t).hom
      g := fun t => (φ.inv.app t).hom
      fg := ?_
      gf := ?_
      nat := ?_ }
  · intro t x
    have h := φ.inv_hom_id_app t
    exact congrArg (fun q => q.hom x) h
  · intro t x
    have h := φ.hom_inv_id_app t
    exact congrArg (fun q => q.hom x) h
  · intro s t hst x y hxy
    have h := φ.hom.naturality (CategoryTheory.homOfLE hst)
    have h2 := congrArg (fun q => q.hom x) h
    have hy : y = ((OMA.S_mo_456823.webbModule k).map (CategoryTheory.homOfLE hst)).hom x := Subtype.ext hxy
    rw [hy]
    exact h2

