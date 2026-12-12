import OMAStatements.S_mo_121967
import Mathlib

/-!
A closed separator gives two disjoint nonempty open sides. The difference of
its distance functions has opposite signs on the two sides and vanishes only
in the separator. Approximate self-embeddings in shrinking zero bands give
an exact copy when they lie in a compact family of injective maps. The
argument does not prescribe the homeomorphism type of the ambient space.
-/

namespace OMA.R_mo_121967_R1

open Set Topology Metric

private theorem open_sides {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsClosed A) (hsep : ¬ IsPreconnected Aᶜ) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧
      Disjoint U V ∧ U ∪ V = Aᶜ := by
  unfold IsPreconnected at hsep
  push Not at hsep
  obtain ⟨U, V, hU, hV, hcover, hUn, hVn, hempty⟩ := hsep
  refine ⟨Aᶜ ∩ U, Aᶜ ∩ V, hA.isOpen_compl.inter hU, hA.isOpen_compl.inter hV,
    hUn, hVn, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x hx hy
    have h : x ∈ Aᶜ ∩ (U ∩ V) := ⟨hx.1, hx.2, hy.2⟩
    exact (hempty ▸ h : x ∈ (∅ : Set X))
  · rw [← Set.inter_union_distrib_left, Set.inter_eq_left.mpr hcover]

private theorem signed_distance {X : Type*} [MetricSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUn : U.Nonempty) (hVn : V.Nonempty) (hd : Disjoint U V) :
    ∃ f : X → ℝ, LipschitzWith 2 f ∧ (∀ x ∈ U, f x < 0) ∧ (∀ x ∈ V, 0 < f x) := by
  let f (x : X) := infDist x U - infDist x V
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [show (2 : NNReal) = 1 + 1 by norm_num]
    exact (Metric.lipschitz_infDist_pt U).sub (Metric.lipschitz_infDist_pt V)
  · intro x hx
    have hnot : x ∉ closure V := by
      intro h
      have hsub : closure V ⊆ Uᶜ := closure_minimal
        (fun y hy hu => Set.disjoint_left.mp hd hu hy) hU.isClosed_compl
      exact hsub h hx
    change infDist x U - infDist x V < 0
    rw [infDist_zero_of_mem hx, sub_neg]
    exact (infDist_pos_iff_notMem_closure hVn).mp hnot
  · intro x hx
    have hnot : x ∉ closure U := by
      intro h
      have hsub : closure U ⊆ Vᶜ := closure_minimal
        (fun y hy hv => Set.disjoint_left.mp hd hy hv) hV.isClosed_compl
      exact hsub h hx
    change 0 < infDist x U - infDist x V
    rw [infDist_zero_of_mem hx, sub_zero]
    exact (infDist_pos_iff_notMem_closure hUn).mp hnot

private theorem exact_embedding {X : Type*} [MetricSpace X] {f : X → ℝ} (hf : Continuous f)
    {K : Set C(X, X)} (hK : IsCompact K) (hinj : ∀ g ∈ K, Function.Injective g)
    (hnear : ∀ ε > (0 : ℝ), ∃ g ∈ K, ∀ x, |f (g x)| ≤ ε) :
    ∃ g : C(X, X), Function.Injective g ∧ ∀ x, f (g x) = 0 := by
  let S (n : ℕ) : Set C(X, X) := {g | ∀ x, |f (g x)| ≤ 1 / (n + 1 : ℝ)}
  have hS (n : ℕ) : IsClosed (S n) := by
    have heq : S n = ⋂ x : X, {g : C(X, X) | |f (g x)| ≤ 1 / (n + 1 : ℝ)} := by
      ext g
      simp [S]
    rw [heq]
    apply isClosed_iInter
    intro x
    exact isClosed_le (hf.comp (continuous_eval_const x)).abs continuous_const
  have hmono : Antitone S := by
    intro i j hij g hg x
    exact (hg x).trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij))
  have hnonempty (n : ℕ) : (K ∩ S n).Nonempty := by
    obtain ⟨g, hg, h⟩ := hnear (1 / (n + 1 : ℝ)) (by positivity)
    exact ⟨g, hg, h⟩
  have hne : (K ∩ ⋂ n, S n).Nonempty :=
    hK.inter_iInter_nonempty S hS fun I => by
      obtain ⟨g, hgK, hg⟩ := hnonempty (I.sup id)
      exact ⟨g, hgK, mem_iInter.mpr fun i => mem_iInter.mpr fun hi =>
        hmono (Finset.le_sup (f := id) hi) hg⟩
  obtain ⟨g, hgK, hg⟩ := hne
  refine ⟨g, hinj g hgK, fun x => ?_⟩
  have hb (n : ℕ) : |f (g x)| ≤ 1 / (n + 1 : ℝ) := (mem_iInter.mp hg n) x
  by_contra hne'
  have hpos : 0 < |f (g x)| := abs_pos.mpr hne'
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / |f (g x)|)
  have hlt : 1 / (n + 1 : ℝ) < |f (g x)| := by
    have h := (div_lt_iff₀ hpos).mp hn
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)).mpr
    nlinarith
  exact (not_lt_of_ge (hb n)) hlt

private def ControlledCopies {X : Type*} [MetricSpace X] (f : X → ℝ) : Prop :=
  ∃ K : Set C(X, X), Equicontinuous (fun g : K => (g.1 : X → X)) ∧
    (∀ x y : X, x ≠ y → ∃ δ > (0 : ℝ), ∀ g ∈ K, δ ≤ dist (g x) (g y)) ∧
    ∀ ε > (0 : ℝ), ∃ g ∈ K, ∀ x, |f (g x)| ≤ ε

/-- Construct a compact separable metric model with equicontinuous near-zero
self-embeddings and separation bounds that are uniform over the approximations. -/
def H1 : Prop :=
  ∃ (X : Type) (_ : MetricSpace X), TopologicalSpace.SeparableSpace X ∧ Nontrivial X ∧ CompactSpace X ∧
    ∀ f : X → ℝ, LipschitzWith 2 f → (∃ x, f x < 0) → (∃ x, 0 < f x) → ControlledCopies f

/-- Arzelà–Ascoli for self-maps of a compact metric space, in the compact-open topology. -/
def H2 : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (K : Set C(X, X)),
    Equicontinuous (fun g : K => (g.1 : X → X)) → IsCompact (closure K)

theorem main : H1 → H2 → type_of% @OMA.S_mo_121967.main := by
  intro hmodel hcompact
  obtain ⟨X, hmetric, hsep, hnt, hcp, hmodel⟩ := hmodel
  let _ := hmetric
  let _ := hsep
  let _ := hnt
  let _ := hcp
  refine ⟨X, hmetric, hsep, hnt, fun A hA hdisconnect => ?_⟩
  obtain ⟨U, V, hU, hV, hUn, hVn, hd, hcov⟩ := open_sides hA hdisconnect
  obtain ⟨f, hf, hneg, hpos⟩ := signed_distance hU hV hUn hVn hd
  obtain ⟨u, hu⟩ := hUn
  obtain ⟨v, hv⟩ := hVn
  obtain ⟨K, heq, hsepK, hnear⟩ := hmodel f hf ⟨u, hneg u hu⟩ ⟨v, hpos v hv⟩
  have hkinj (g : C(X, X)) (hg : g ∈ closure K) : Function.Injective g := by
    intro x y hxy
    by_contra hne
    obtain ⟨δ, hδ, hbound⟩ := hsepK x y hne
    have hclosed : IsClosed {k : C(X, X) | δ ≤ dist (k x) (k y)} :=
      isClosed_le continuous_const ((continuous_eval_const x).dist (continuous_eval_const y))
    have h := closure_minimal (fun k hk => hbound k hk) hclosed hg
    change δ ≤ dist (g x) (g y) at h
    rw [hxy, dist_self] at h
    exact (not_le_of_gt hδ) h
  obtain ⟨g, hginj, hg⟩ := exact_embedding hf.continuous (hcompact X K heq) hkinj
    (fun ε hε => by
      obtain ⟨k, hk, hb⟩ := hnear ε hε
      exact ⟨k, subset_closure hk, hb⟩)
  have he := (g.continuous.isClosedEmbedding hginj).isEmbedding
  refine ⟨range g, ?_, ⟨he.toHomeomorph.symm⟩⟩
  rintro _ ⟨x, rfl⟩
  by_contra hn
  have h : g x ∈ U ∪ V := hcov ▸ hn
  rcases h with h | h
  · exact (ne_of_lt (hneg _ h)) (hg x)
  · exact (ne_of_gt (hpos _ h)) (hg x)

end OMA.R_mo_121967_R1
