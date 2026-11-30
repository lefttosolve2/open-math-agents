import OMAStatements.S_arxiv_2611_34299
import Mathlib

/-!
arxiv-2611.34299: for every `ℓ ≥ 3` there are two `C_ℓ`-factors on a common vertex set with no
cooperative coloring (arXiv 2611.34299, Lemma 3.4, "Cooperative colorings of cycles and uniform
cycle factors").

Both factors are a single `ℓ`-cycle on `Fin ℓ`.

* `ℓ` odd: `G₁ = G₂ = C_ℓ`. On an edge common to both graphs the indicator of `I₁` must change
  (both ends in `I₁` breaks independence in `G₁`; both ends outside `I₁` puts them in `I₂`, breaking
  independence in `G₂`). So the indicator alternates around an odd cycle, which is impossible.
* `ℓ` even: `G₁` is the cycle `0,1,2,…,ℓ-1` and `G₂` is the cycle `0,2,1,3,4,…,ℓ-1` (the pull-back
  of `G₁` along the transposition `(1 2)`). The edges `{1,2}`, `{3,4}, …, {ℓ-2,ℓ-1}`, `{ℓ-1,0}` are
  common, so the indicator alternates along `3,4,…,ℓ-1,0` and on `{1,2}`; hence `0 ∈ I₁ ↔ 3 ∉ I₁`
  and `1 ∈ I₁ ↔ 2 ∉ I₁`. The `G₁`-edges `{0,1}`, `{2,3}` and the `G₂`-edges `{0,2}`, `{1,3}` then
  leave no consistent choice.

AI-assisted (Claude). Credit @timlantin. The statement is Lemma 3.4 of arXiv 2611.34299, due to
Xuqing Bai, Zhipeng Gao, Bi Li and Xin Zhang.
-/

open OMA.S_arxiv_2611_34299 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_34299.main := by
  intro ℓ hℓ
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 2 := ⟨ℓ - 2, by omega⟩
  -- edges of the cycle
  have hsucc : ∀ u v : Fin (n + 2), v.val = u.val + 1 →
      (SimpleGraph.cycleGraph (n + 2)).Adj u v := by
    intro u v h
    have hvlt := v.isLt
    have hv : v = u + 1 := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one, h, Nat.mod_eq_of_lt (by omega)]
    subst hv
    rw [SimpleGraph.cycleGraph_adj]
    right; simp
  have hlast : ∀ u v : Fin (n + 2), u.val = n + 1 → v.val = 0 →
      (SimpleGraph.cycleGraph (n + 2)).Adj u v := by
    intro u v hu h
    have hv : v = u + 1 := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one, hu, h]; simp
    subst hv
    rw [SimpleGraph.cycleGraph_adj]
    right; simp
  -- a relabelled cycle is a cycle factor
  have hfac : ∀ σ : Fin (n + 2) ≃ Fin (n + 2),
      IsCycleFactor (n + 2) ((SimpleGraph.cycleGraph (n + 2)).comap σ) := by
    intro σ
    refine ⟨1, σ.trans (Equiv.uniqueProd (Fin (n + 2)) (Fin 1)).symm, fun u v => ?_⟩
    constructor
    · intro h
      exact ⟨Subsingleton.elim _ _, by simpa using h⟩
    · rintro ⟨_, h⟩
      simpa using h
  -- on a common edge the indicator of `I₁` changes
  have alt : ∀ (G₁ G₂ : SimpleGraph (Fin (n + 2))) (I₁ I₂ : Set (Fin (n + 2))),
      G₁.IsIndepSet I₁ → G₂.IsIndepSet I₂ → I₁ ∪ I₂ = Set.univ →
      ∀ u v, G₁.Adj u v → G₂.Adj u v → (v ∈ I₁ ↔ ¬ u ∈ I₁) := by
    intro G₁ G₂ I₁ I₂ h1 h2 hc u v a1 a2
    have hu : u ∈ I₁ ∪ I₂ := hc ▸ Set.mem_univ u
    have hv : v ∈ I₁ ∪ I₂ := hc ▸ Set.mem_univ v
    constructor
    · intro hv' hu'
      exact h1 hu' hv' a1.ne a1
    · intro hnu
      rcases hv with hv | hv
      · exact hv
      · rcases hu with hu | hu
        · exact absurd hu hnu
        · exact absurd a2 (h2 hu hv a2.ne)
  rcases Nat.even_or_odd n with hn | hn
  · -- `ℓ = n + 2` even, `n ≥ 2`
    have hn2 : 2 ≤ n := by
      rcases hn with ⟨m, hm⟩
      omega
    let s : Fin (n + 2) ≃ Fin (n + 2) := Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩
    have hs1 : s ⟨1, by omega⟩ = ⟨2, by omega⟩ := Equiv.swap_apply_left _ _
    have hs2 : s ⟨2, by omega⟩ = ⟨1, by omega⟩ := Equiv.swap_apply_right _ _
    have hsf : ∀ (i : ℕ) (hi : i < n + 2), i ≠ 1 → i ≠ 2 → s ⟨i, hi⟩ = ⟨i, hi⟩ := by
      intro i hi h1 h2
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h; exact h1 (Fin.mk.inj h)
      · intro h; exact h2 (Fin.mk.inj h)
    refine ⟨Fin (n + 2), inferInstance, (SimpleGraph.cycleGraph (n + 2)).comap (Equiv.refl _),
      (SimpleGraph.cycleGraph (n + 2)).comap s, hfac _, hfac s, ?_⟩
    rintro ⟨I₁, I₂, h1, h2, hc⟩
    have A := alt _ _ I₁ I₂ h1 h2 hc
    have g1 : ∀ u v : Fin (n + 2), (SimpleGraph.cycleGraph (n + 2)).Adj u v →
        ((SimpleGraph.cycleGraph (n + 2)).comap (Equiv.refl (Fin (n + 2)))).Adj u v :=
      fun _ _ h => h
    have g2 : ∀ u v : Fin (n + 2), (SimpleGraph.cycleGraph (n + 2)).Adj (s u) (s v) →
        ((SimpleGraph.cycleGraph (n + 2)).comap s).Adj u v :=
      fun _ _ h => h
    have key : ∀ (i : ℕ) (hi : i < n + 2), 3 ≤ i →
        ((⟨i, hi⟩ : Fin (n + 2)) ∈ I₁ ↔ ((⟨3, by omega⟩ : Fin (n + 2)) ∈ I₁ ↔ Odd i)) := by
      intro i
      induction i with
      | zero => intro hi h3; omega
      | succ k ih =>
        intro hi h3
        rcases Nat.eq_or_lt_of_le h3 with h | h
        · have hk : k = 2 := by omega
          subst hk
          have : Odd (2 + 1) := by decide
          tauto
        · have a := A ⟨k, by omega⟩ ⟨k + 1, hi⟩ (g1 _ _ (hsucc _ _ rfl))
            (g2 _ _ (by
              rw [hsf k (by omega) (by omega) (by omega), hsf (k + 1) hi (by omega) (by omega)]
              exact hsucc _ _ rfl))
          have b := ih (by omega) (by omega)
          have c : Odd (k + 1) ↔ ¬ Odd k := Nat.odd_add_one
          tauto
    have k1 := key (n + 1) (by omega) (by omega)
    have hodd : Odd (n + 1) := hn.add_one
    have e0 := A ⟨n + 1, by omega⟩ ⟨0, by omega⟩ (g1 _ _ (hlast _ _ rfl rfl))
      (g2 _ _ (by
        rw [hsf (n + 1) (by omega) (by omega) (by omega), hsf 0 (by omega) (by omega) (by omega)]
        exact hlast _ _ rfl rfl))
    have e12 := A ⟨1, by omega⟩ ⟨2, by omega⟩ (g1 _ _ (hsucc _ _ rfl))
      (g2 _ _ (by
        rw [hs1, hs2]
        exact (hsucc _ _ rfl).symm))
    have a01 : ((SimpleGraph.cycleGraph (n + 2)).comap (Equiv.refl (Fin (n + 2)))).Adj
        ⟨0, by omega⟩ ⟨1, by omega⟩ := g1 _ _ (hsucc _ _ rfl)
    have a23 : ((SimpleGraph.cycleGraph (n + 2)).comap (Equiv.refl (Fin (n + 2)))).Adj
        ⟨2, by omega⟩ ⟨3, by omega⟩ := g1 _ _ (hsucc _ _ rfl)
    have b02 : ((SimpleGraph.cycleGraph (n + 2)).comap s).Adj
        ⟨0, by omega⟩ ⟨2, by omega⟩ := g2 _ _ (by
      rw [hsf 0 (by omega) (by omega) (by omega), hs2]
      exact hsucc _ _ rfl)
    have b13 : ((SimpleGraph.cycleGraph (n + 2)).comap s).Adj
        ⟨1, by omega⟩ ⟨3, by omega⟩ := g2 _ _ (by
      rw [hs1, hsf 3 (by omega) (by omega) (by omega)]
      exact hsucc _ _ rfl)
    have g01 : ¬ ((⟨0, by omega⟩ : Fin (n + 2)) ∈ I₁ ∧ (⟨1, by omega⟩ : Fin (n + 2)) ∈ I₁) :=
      fun h => h1 h.1 h.2 a01.ne a01
    have g23 : ¬ ((⟨2, by omega⟩ : Fin (n + 2)) ∈ I₁ ∧ (⟨3, by omega⟩ : Fin (n + 2)) ∈ I₁) :=
      fun h => h1 h.1 h.2 a23.ne a23
    have f02 : ¬ ((⟨0, by omega⟩ : Fin (n + 2)) ∈ I₂ ∧ (⟨2, by omega⟩ : Fin (n + 2)) ∈ I₂) :=
      fun h => h2 h.1 h.2 b02.ne b02
    have f13 : ¬ ((⟨1, by omega⟩ : Fin (n + 2)) ∈ I₂ ∧ (⟨3, by omega⟩ : Fin (n + 2)) ∈ I₂) :=
      fun h => h2 h.1 h.2 b13.ne b13
    have c0 : (⟨0, by omega⟩ : Fin (n + 2)) ∈ I₁ ∪ I₂ := hc ▸ Set.mem_univ _
    have c1 : (⟨1, by omega⟩ : Fin (n + 2)) ∈ I₁ ∪ I₂ := hc ▸ Set.mem_univ _
    have c2 : (⟨2, by omega⟩ : Fin (n + 2)) ∈ I₁ ∪ I₂ := hc ▸ Set.mem_univ _
    have c3 : (⟨3, by omega⟩ : Fin (n + 2)) ∈ I₁ ∪ I₂ := hc ▸ Set.mem_univ _
    rw [Set.mem_union] at c0 c1 c2 c3
    have e03 : (⟨0, by omega⟩ : Fin (n + 2)) ∈ I₁ ↔ ¬ (⟨3, by omega⟩ : Fin (n + 2)) ∈ I₁ := by
      rw [e0, k1]
      simp [hodd]
    by_cases p0 : (⟨0, by omega⟩ : Fin (n + 2)) ∈ I₁
    · have p3 := e03.mp p0
      have p1 : ¬ (⟨1, by omega⟩ : Fin (n + 2)) ∈ I₁ := fun h => g01 ⟨p0, h⟩
      exact f13 ⟨c1.resolve_left p1, c3.resolve_left p3⟩
    · have p3 : (⟨3, by omega⟩ : Fin (n + 2)) ∈ I₁ := by
        by_contra h
        exact p0 (e03.mpr h)
      have p2 : ¬ (⟨2, by omega⟩ : Fin (n + 2)) ∈ I₁ := fun h => g23 ⟨h, p3⟩
      exact f02 ⟨c0.resolve_left p0, c2.resolve_left p2⟩
  · -- `ℓ = n + 2` odd
    refine ⟨Fin (n + 2), inferInstance, (SimpleGraph.cycleGraph (n + 2)).comap (Equiv.refl _),
      (SimpleGraph.cycleGraph (n + 2)).comap (Equiv.refl _), hfac _, hfac _, ?_⟩
    rintro ⟨I₁, I₂, h1, h2, hc⟩
    have A := alt _ _ I₁ I₂ h1 h2 hc
    have g1 : ∀ u v : Fin (n + 2), (SimpleGraph.cycleGraph (n + 2)).Adj u v →
        ((SimpleGraph.cycleGraph (n + 2)).comap (Equiv.refl (Fin (n + 2)))).Adj u v :=
      fun _ _ h => h
    have key : ∀ (i : ℕ) (hi : i < n + 2),
        ((⟨i, hi⟩ : Fin (n + 2)) ∈ I₁ ↔ ((⟨0, by omega⟩ : Fin (n + 2)) ∈ I₁ ↔ Even i)) := by
      intro i
      induction i with
      | zero =>
        intro hi
        have : Even 0 := by decide
        tauto
      | succ k ih =>
        intro hi
        have a := A ⟨k, by omega⟩ ⟨k + 1, hi⟩ (g1 _ _ (hsucc _ _ rfl)) (g1 _ _ (hsucc _ _ rfl))
        have b := ih (by omega)
        have c : Even (k + 1) ↔ ¬ Even k := Nat.even_add_one
        tauto
    have k1 := key (n + 1) (by omega)
    have heven : Even (n + 1) := hn.add_one
    have e0 := A ⟨n + 1, by omega⟩ ⟨0, by omega⟩ (g1 _ _ (hlast _ _ rfl rfl))
      (g1 _ _ (hlast _ _ rfl rfl))
    tauto
