import OMAStatements.S_arxiv_2410_04069
import Mathlib

-- Lemma 2.2 of arXiv:2410.04069. The continuous function z -> d(z, T z) attains its minimum at
-- some p; proximality of (x, T x) makes the infimum 0, so T p = p. For a minimal point x with
-- positive orbit closure O, minimality gives T(O) = O, so the backward orbit also stays in O;
-- proximality of (x, p) then puts p in O, and the invariant set {p} must be all of O.


open OMA.S_arxiv_2410_04069 Filter

theorem q1 {X : Type*} [MetricSpace X] (T : X → X) (p : X) (hp : T p = p) :
    IsMinimalPoint T p := by
  have z1 : closure (Set.range fun n : ℕ => T^[n] p) = {p} := by
    have : (Set.range fun n : ℕ => T^[n] p) = {p} := by
      ext z
      simp only [Set.mem_range, Set.mem_singleton_iff, Function.iterate_fixed hp]
      constructor
      · rintro ⟨_, rfl⟩; rfl
      · intro h; exact ⟨0, h.symm⟩
    rw [this, closure_singleton]
  intro A _ z2 _ z0
  rw [z1] at z0 ⊢
  exact (Set.Nonempty.subset_singleton_iff z2).mp z0


open OMA.S_arxiv_2410_04069 Filter in
theorem OMA.solution : type_of% @OMA.S_arxiv_2410_04069.main := by
  intro X _ _ _ T h
  obtain ⟨p, -, hpmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (f := fun z : X => dist z (T z)) (by fun_prop : Continuous fun z : X => dist z (T z)).continuousOn
  have z2 : ∀ a : X, dist p (T p) ≤ dist a (T a) := fun a => hpmin (Set.mem_univ a)
  have hp : T p = p := by
    obtain ⟨x⟩ := ‹Nonempty X›
    have z8 : ∀ ε > 0, dist p (T p) < ε := by
      intro ε hε
      rcases h x (T x) with h1 | h1
      · obtain ⟨n, hn⟩ := (h1 ε hε).exists
        have e : T (T^[n] x) = T^[n] (T x) :=
          (Function.iterate_succ_apply' T n x).symm.trans (Function.iterate_succ_apply T n x)
        exact lt_of_le_of_lt (z2 _) (by rw [e]; exact hn)
      · obtain ⟨n, hn⟩ := (h1 ε hε).exists
        have hc : Function.Commute (⇑T) (⇑T.symm) := fun z => by simp
        have e : T (T.symm^[n] x) = T.symm^[n] (T x) := (hc.iterate_right n).eq x
        exact lt_of_le_of_lt (z2 _) (by rw [e]; exact hn)
    by_contra hne
    exact lt_irrefl _ (z8 _ (dist_pos.2 (Ne.symm hne)))
  have z0 : ∀ x : X, IsMinimalPoint T x → x = p := by
    intro x hx
    set O := closure (Set.range fun n : ℕ => T^[n] x) with hO
    have z3 : x ∈ O := subset_closure ⟨0, rfl⟩
    have z1 : T '' O ⊆ O := by
      refine (image_closure_subset_closure_image T.continuous).trans (closure_mono ?_)
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n + 1, Function.iterate_succ_apply' T n x⟩
    have z5 : T '' O = O :=
      hx (T '' O) ((isClosed_closure.isCompact.image T.continuous).isClosed)
        (Set.Nonempty.image _ ⟨x, z3⟩) (Set.image_mono z1) z1
    have z4 : ∀ n : ℕ, T.symm^[n] x ∈ O := by
      intro n
      induction n with
      | zero => exact z3
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        have h2 : T.symm^[n] x ∈ T '' O := z5.symm ▸ ih
        obtain ⟨z, hz, hzz⟩ := h2
        rw [← hzz]
        simpa using hz
    have z7 : p ∈ O := by
      rcases h x p with h1 | h1
      · rw [hO, Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨n, hn⟩ := (h1 ε hε).exists
        rw [Function.iterate_fixed hp] at hn
        exact ⟨_, ⟨n, rfl⟩, by rwa [dist_comm]⟩
      · have h3 : p ∈ closure O := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          obtain ⟨n, hn⟩ := (h1 ε hε).exists
          have z6 : T.symm p = p := by rw [T.symm_apply_eq, hp]
          rw [Function.iterate_fixed z6] at hn
          exact ⟨_, z4 n, by rwa [dist_comm]⟩
        rwa [isClosed_closure.closure_eq] at h3
    have h4 := hx {p} isClosed_singleton (Set.singleton_nonempty p) (by simp [hp])
      (by simpa using z7)
    have h5 : x ∈ ({p} : Set X) := h4 ▸ z3
    exact h5
  exact ⟨p, hp, fun q hq => z0 q (q1 T q hq), q1 T p hp, z0⟩
