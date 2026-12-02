import OMAStatements.S_arxiv_2408_01461
import Mathlib

open Topology Filter

theorem OMA.evLemma {Y : Type} [TopologicalSpace Y] (h : Y → ℕ) (hc : Continuous h) (y : Y) :
    ∀ᶠ z in 𝓝 y, h z = h y := by
  have := hc.continuousAt (x := y)
  rw [ContinuousAt, nhds_discrete ℕ] at this
  exact tendsto_pure.1 this

theorem OMA.chiEx {X : Type} [TopologicalSpace X] (V : Set X) (hV : IsClopen V) :
    ∃ c : C(X, ℕ), ∀ x, (x ∈ V → c x = 1) ∧ (x ∉ V → c x = 0) := by
  classical
  refine ⟨⟨fun x => if x ∈ V then 1 else 0, ?_⟩, fun x => ⟨fun h => by show (if x ∈ V then 1 else 0) = 1; simp [h],
    fun h => by show (if x ∈ V then 1 else 0) = 0; simp [h]⟩⟩
  apply Continuous.if
  · intro a ha; simp [hV.frontier_eq] at ha
  · exact continuous_const
  · exact continuous_const

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_01461.main := by
  intro X _ _ _ hB
  classical
  set e : X → (C(X, ℕ) → ℕ) := fun x f => f x with he
  have hcont : Continuous e := continuous_pi fun f => f.continuous
  have hind : IsInducing e := by
    rw [isInducing_iff_nhds]
    intro x
    apply le_antisymm
    · exact (hcont.tendsto x).le_comap
    · intro U hU
      obtain ⟨V, hV, hxV, hVU⟩ := hB.mem_nhds_iff.1 hU
      obtain ⟨c, hc⟩ := OMA.chiEx V hV
      have h1 : ∀ᶠ z in 𝓝 (e x), z c = e x c :=
        OMA.evLemma (fun z => z c) (continuous_apply c) (e x)
      refine Filter.mem_comap.2 ⟨_, h1, ?_⟩
      intro z hz
      apply hVU
      by_contra hzV
      have : c z = c x := hz
      rw [(hc z).2 hzV, (hc x).1 hxV] at this
      exact absurd this (by norm_num)
  refine ⟨⟨hind, hind.injective⟩, ?_⟩
  apply isClosed_of_closure_subset
  intro y hy
  by_contra hny
  have hsep : ∀ x, ∃ f : C(X, ℕ), f x ≠ y f := by
    intro x
    have : e x ≠ y := fun h => hny ⟨x, h⟩
    exact Function.ne_iff.1 this
  obtain ⟨r, hrc, hrU⟩ := (isLindelof_univ (X := X)).elim_countable_subcover
    (fun f : C(X, ℕ) => {x | f x ≠ y f})
    (fun f => isOpen_ne_fun f.continuous continuous_const)
    (fun x _ => by obtain ⟨f, hf⟩ := hsep x; exact Set.mem_iUnion.2 ⟨f, hf⟩)
  obtain ⟨_, _, x0, rfl⟩ := mem_closure_iff_nhds.1 hy Set.univ univ_mem
  have hrne : r.Nonempty := by
    have := hrU (Set.mem_univ x0)
    simp only [Set.mem_iUnion] at this
    obtain ⟨i, hi, _⟩ := this
    exact ⟨i, hi⟩
  obtain ⟨φ, hφ⟩ := hrc.exists_eq_range hrne
  have hex : ∀ x, ∃ n, φ n x ≠ y (φ n) := by
    intro x
    have := hrU (Set.mem_univ x)
    simp only [Set.mem_iUnion] at this
    obtain ⟨i, hi, hx⟩ := this
    rw [hφ] at hi
    obtain ⟨n, rfl⟩ := hi
    exact ⟨n, hx⟩
  let g : X → ℕ := fun x => Nat.find (hex x)
  have hg : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [ContinuousAt, nhds_discrete ℕ, tendsto_pure]
    have hall : ∀ᶠ z in 𝓝 x, ∀ i ∈ Finset.range (g x + 1), φ i z = φ i x :=
      (Filter.eventually_all_finset _).2 fun i _ => OMA.evLemma (φ i) (φ i).continuous x
    filter_upwards [hall] with z hz
    show Nat.find (hex z) = g x
    rw [Nat.find_eq_iff]
    constructor
    · rw [hz (g x) (by simp)]; exact Nat.find_spec (hex x)
    · intro n hn
      rw [hz n (by simp; omega)]
      exact Nat.find_min (hex x) hn
  let G : C(X, ℕ) := ⟨g, hg⟩
  have hW : ∀ᶠ z in 𝓝 y, z G = y G ∧ ∀ i ∈ Finset.range (y G + 1), z (φ i) = y (φ i) :=
    (OMA.evLemma (fun z => z G) (continuous_apply G) y).and
      ((Filter.eventually_all_finset _).2 fun i _ =>
        OMA.evLemma (fun z => z (φ i)) (continuous_apply _) y)
  obtain ⟨_, hzW, x, rfl⟩ := mem_closure_iff_nhds.1 hy _ hW
  obtain ⟨h1, h2⟩ := hzW
  have hgx : g x = y G := h1
  have := Nat.find_spec (hex x)
  change φ (g x) x ≠ y (φ (g x)) at this
  rw [hgx] at this
  exact this (h2 (y G) (by simp))
