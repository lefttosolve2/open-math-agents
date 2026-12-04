import OMAStatements.S_mo_344840
import Mathlib

/-!
Fix ε. Around each point x, equicontinuity and continuity of f give an open set W x on which the
interpolants and f all move by less than ε / 5, and density gives a sample point s x in W x, present
in all samples from some index N x on. For y in W x and n ≥ N x, the interpolant equals f at s x, so
a four-step triangle inequality bounds dist (f y) (interp n y) by 4ε / 5. Compactness of K leaves
finitely many x, and the largest of their indices N x works for all of K.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_344840.main := by
  intro D _ samples f interp hmono hdense hf hequi hint K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hε5 : 0 < ε / 5 := by linarith
  have hW : ∀ x : D, ∃ W : Set D, IsOpen W ∧ x ∈ W ∧ ∀ y ∈ W,
      (∀ n, dist (interp n x) (interp n y) < ε / 5) ∧ dist (f y) (f x) < ε / 5 := by
    intro x
    have h1 := Metric.equicontinuousAt_iff_right.mp (hequi x) (ε / 5) hε5
    have h2 : ∀ᶠ y in 𝓝 x, dist (f y) (f x) < ε / 5 :=
      hf.continuousAt.eventually (Metric.ball_mem_nhds (f x) hε5)
    obtain ⟨W, hWsub, hWo, hxW⟩ := mem_nhds_iff.mp (h1.and h2)
    exact ⟨W, hWo, hxW, fun y hy => hWsub hy⟩
  choose W hWo hxW hWp using hW
  have hS : ∀ x : D, ∃ N : ℕ, ∃ s ∈ W x, s ∈ samples N := by
    intro x
    obtain ⟨s, hs, hsW⟩ := hdense.exists_mem_open (hWo x) ⟨x, hxW x⟩
    obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hs
    exact ⟨N, s, hsW, hN⟩
  choose N s hsW hsN using hS
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover W (fun x _ => (hWo x).mem_nhds (hxW x))
  refine Filter.eventually_atTop.mpr ⟨t.sup N, fun n hn y hy => ?_⟩
  obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.mp (ht hy)
  have hNn : N x ≤ n := (Finset.le_sup hxt).trans hn
  have hsn : s x ∈ samples n := hmono hNn (hsN x)
  have e1 := (hWp x y hyx).2
  have e2 := (hWp x (s x) (hsW x)).2
  have e3 := (hWp x (s x) (hsW x)).1 n
  have e4 := (hWp x y hyx).1 n
  rw [hint n (s x) hsn] at e3
  simp only [Real.dist_eq, abs_sub_lt_iff] at e1 e2 e3 e4 ⊢
  constructor <;> linarith
