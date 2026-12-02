import OMAStatements.S_arxiv_2609_01509
import Mathlib

-- Problem: invariant sets and attracting blocks along a semiconjugacy (arXiv 2609.01509)
-- Upstream: formal-conjectures statements/arxiv-2609.01509.lean (declaration
-- OMA.S_arxiv_2609_01509.main)
-- Theorem 1.1: images of invariant sets are invariant; an invariant set S of g lifts to the set
-- of points of E⁻¹(S) with a full backward f-orbit inside E⁻¹(S); every z ∈ S has such a lift by
-- compactness of ℕ → X (a decreasing sequence of nonempty closed sets of finite backward orbits
-- over a backward g-orbit of z in S). Theorem 1.4: some ν > 0 has residual < ν and the open
-- ν-thickening of g(N) inside N; the preimage of that thickening is an open subset of E⁻¹(N)
-- containing f(E⁻¹(N)).

namespace OMA.Parxiv260901509

open OMA.S_arxiv_2609_01509

theorem iter_comm {X Z : Type*} {f : X → X} {g : Z → Z} {E : X → Z}
    (h : ∀ x, E (f x) = g (E x)) (k : ℕ) (x : X) : E (f^[k] x) = g^[k] (E x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, h]

theorem back_chain {Z : Type*} (g : Z → Z) (S : Set Z) (hS : g '' S = S) (z : Z) (hz : z ∈ S) :
    ∃ b : ℕ → Z, b 0 = z ∧ ∀ n, b n ∈ S ∧ g (b (n + 1)) = b n := by
  have pre : ∀ w : S, ∃ v : S, g v = w := fun w => by
    have : (w : Z) ∈ g '' S := hS.symm ▸ w.2
    obtain ⟨v, hv, e⟩ := this
    exact ⟨⟨v, hv⟩, e⟩
  choose p hp using pre
  refine ⟨fun n => (p^[n] ⟨z, hz⟩ : S), rfl, fun n => ⟨(p^[n] ⟨z, hz⟩).2, ?_⟩⟩
  show g (p^[n + 1] ⟨z, hz⟩ : Z) = (p^[n] ⟨z, hz⟩ : Z)
  rw [Function.iterate_succ_apply', hp]

theorem back_iter {Z : Type*} (g : Z → Z) (b : ℕ → Z) (hb : ∀ n, g (b (n + 1)) = b n)
    (j n : ℕ) : g^[j] (b (n + j)) = b n := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, show n + (j + 1) = n + j + 1 by omega, hb, ih]

theorem lift {X Z : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Z] [T2Space Z] (f : X → X) (g : Z → Z) (E : X → Z)
    (hf : Continuous f) (hE : Continuous E) (hsurj : Function.Surjective E)
    (hc : ∀ x, E (f x) = g (E x)) (b : ℕ → Z) (hb : ∀ n, g (b (n + 1)) = b n) :
    ∃ s : ℕ → X, ∀ n, E (s n) = b n ∧ f (s (n + 1)) = s n := by
  let C : ℕ → Set (ℕ → X) := fun m => {s | ∀ n < m, E (s n) = b n ∧ f (s (n + 1)) = s n}
  have hanti : ∀ m, C (m + 1) ⊆ C m := fun m s hs n hn => hs n (by omega)
  have hne : ∀ m, (C m).Nonempty := by
    intro m
    obtain ⟨x, hx⟩ := hsurj (b m)
    refine ⟨fun n => f^[m - n] x, fun n hn => ⟨?_, ?_⟩⟩
    · show E (f^[m - n] x) = b n
      rw [iter_comm hc, hx]
      have := back_iter g b hb (m - n) n
      rwa [show n + (m - n) = m by omega] at this
    · show f (f^[m - (n + 1)] x) = f^[m - n] x
      rw [← Function.iterate_succ_apply' f]
      congr 1
      omega
  have hcl : ∀ m, IsClosed (C m) := by
    intro m
    have : C m = ⋂ n ∈ Finset.range m,
        ({s : ℕ → X | E (s n) = b n} ∩ {s | f (s (n + 1)) = s n}) := by
      ext s
      simp [C]
    rw [this]
    refine isClosed_biInter fun n _ => (isClosed_eq ?_ continuous_const).inter (isClosed_eq ?_ ?_)
      <;> fun_prop
  obtain ⟨s, hs⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C hanti hne
    (hcl 0).isCompact hcl
  exact ⟨s, fun n => (Set.mem_iInter.1 hs (n + 1)) n (by omega)⟩

end OMA.Parxiv260901509

open OMA.Parxiv260901509 OMA.S_arxiv_2609_01509 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_01509.main := by
  refine ⟨fun X Z _ _ _ _ f g E hf hg hE hsurj hc => ⟨?_, ?_⟩,
    fun X Z _ _ _ _ f g E N hf hg hE hN hres => ?_⟩
  · intro S hS
    calc g '' (E '' S) = E '' (f '' S) := by
          rw [Set.image_image, Set.image_image]
          simp only [hc]
      _ = E '' S := by rw [hS]
  · intro S hS
    refine ⟨{x | ∃ s : ℕ → X, s 0 = x ∧ ∀ n, E (s n) ∈ S ∧ f (s (n + 1)) = s n}, ?_, ?_⟩
    · ext x
      constructor
      · rintro ⟨y, ⟨s, hs0, hs⟩, rfl⟩
        refine ⟨fun n => Nat.casesOn n (f y) s, rfl, fun n => ?_⟩
        cases n with
        | zero =>
          refine ⟨?_, ?_⟩
          · show E (f y) ∈ S
            rw [hc, ← hs0, ← hS]
            exact ⟨_, (hs 0).1, rfl⟩
          · show f (s 0) = f y
            rw [hs0]
        | succ n => exact ⟨(hs n).1, (hs n).2⟩
      · rintro ⟨s, hs0, hs⟩
        exact ⟨s 1, ⟨fun n => s (n + 1), rfl, fun n => hs (n + 1)⟩, by rw [(hs 0).2, hs0]⟩
    · ext z
      constructor
      · rintro ⟨x, ⟨s, rfl, hs⟩, rfl⟩
        exact (hs 0).1
      · intro hz
        obtain ⟨b, hb0, hb⟩ := back_chain g S hS z hz
        obtain ⟨s, hs⟩ := lift f g E hf hE hsurj hc b (fun n => (hb n).2)
        exact ⟨s 0, ⟨s, rfl, fun n => ⟨(hs n).1 ▸ (hb n).1, (hs n).2⟩⟩, (hs 0).1.trans hb0⟩
  · obtain ⟨hNc, hNi⟩ := hN
    obtain ⟨ν, hν⟩ := lt_iSup_iff.1 hres
    obtain ⟨hν0, hν'⟩ := lt_iSup_iff.1 hν
    obtain ⟨hth, hlt⟩ := lt_iSup_iff.1 hν'
    refine ⟨(hNc.isClosed.preimage hE).isCompact, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hopen : IsOpen (E ⁻¹' Metric.thickening ν (g '' N)) :=
      Metric.isOpen_thickening.preimage hE
    have hsub : E ⁻¹' Metric.thickening ν (g '' N) ⊆ E ⁻¹' N := Set.preimage_mono hth
    apply interior_maximal hsub hopen
    show E (f x) ∈ Metric.thickening ν (g '' N)
    refine Metric.mem_thickening_iff.2 ⟨g (E x), ⟨E x, hx, rfl⟩, ?_⟩
    have h1 : edist (g (E x)) (E (f x)) ≤ residual f g E N :=
      le_iSup₂ (f := fun y (_ : y ∈ E ⁻¹' N) => edist (g (E y)) (E (f y))) x hx
    have h2 : edist (g (E x)) (E (f x)) < ENNReal.ofReal ν := h1.trans_lt hlt
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hν0, dist_comm] at h2
    exact h2
