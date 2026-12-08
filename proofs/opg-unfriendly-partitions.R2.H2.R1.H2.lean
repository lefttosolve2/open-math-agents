import OMAReductions.R_opg_unfriendly_partitions_R2_H2_R1

-- Step opg-unfriendly-partitions.R2.H2.R1.H2: hypothesis H2 of reduction opg-unfriendly-partitions.R2.H2.R1
-- Credit: @josephabickel

namespace UnfriendlyBiasProof

open OMA.S_opg_unfriendly_partitions

private inductive W (V : Type) : Type where
  | copy (i : Fin 3) (v : V)
  | pole (i : Fin 3)
  | wf (i : Fin 3) (v : V) (k : ℕ)
  | vf (i : Fin 3) (v : V) (k : ℕ) (r : Fin 3)
  | xt (i : Fin 3) (v : V) (k : ℕ)
  | wt (i : Fin 3) (v : V) (k : ℕ) (b : Fin 2)
  | vt (i : Fin 3) (v : V) (k : ℕ) (b : Fin 2) (r : Fin 3)

private lemma countable_W (V : Type) [Countable V] : Countable (W V) := by
  let enc : W V →
      (Fin 3 × V) ⊕ Fin 3 ⊕ (Fin 3 × V × ℕ) ⊕ (Fin 3 × V × ℕ × Fin 3) ⊕
      (Fin 3 × V × ℕ) ⊕ (Fin 3 × V × ℕ × Fin 2) ⊕ (Fin 3 × V × ℕ × Fin 2 × Fin 3)
    | .copy i v => Sum.inl (i, v)
    | .pole i => Sum.inr (Sum.inl i)
    | .wf i v k => Sum.inr (Sum.inr (Sum.inl (i, v, k)))
    | .vf i v k r => Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, v, k, r))))
    | .xt i v k => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, v, k)))))
    | .wt i v k b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, v, k, b))))))
    | .vt i v k b r => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, v, k, b, r))))))
  have hinj : Function.Injective enc := by
    intro a b h
    cases a <;> cases b <;> simp_all [enc]
  exact hinj.countable

private def HAdj {V : Type} (G : SimpleGraph V) (bias : V → Bool → ℕ) : W V → W V → Prop
  | .copy i v, .copy j w => i = j ∧ G.Adj v w
  | .copy i v, .wf j w k => i = j ∧ v = w ∧ k < bias v false
  | .wf j w k, .copy i v => i = j ∧ v = w ∧ k < bias v false
  | .copy i v, .xt j w k => i = j ∧ v = w ∧ k < bias v true
  | .xt j w k, .copy i v => i = j ∧ v = w ∧ k < bias v true
  | .wf i v k, .vf j w l _ => i = j ∧ v = w ∧ k = l
  | .vf j w l _, .wf i v k => i = j ∧ v = w ∧ k = l
  | .vf i _ _ _, .pole j => j ≠ i
  | .pole j, .vf i _ _ _ => j ≠ i
  | .xt i v k, .wt j w l _ => i = j ∧ v = w ∧ k = l
  | .wt j w l _, .xt i v k => i = j ∧ v = w ∧ k = l
  | .wt i v k b, .vt j w l b' _ => i = j ∧ v = w ∧ k = l ∧ b = b'
  | .vt j w l b' _, .wt i v k b => i = j ∧ v = w ∧ k = l ∧ b = b'
  | .vt i _ _ _ _, .pole j => j ≠ i
  | .pole j, .vt i _ _ _ _ => j ≠ i
  | _, _ => False

private def HGraph {V : Type} (G : SimpleGraph V) (bias : V → Bool → ℕ) : SimpleGraph (W V) where
  Adj := HAdj G bias
  symm := ⟨fun a b h => by
    cases a <;> cases b <;> simp only [HAdj] at h ⊢
    · exact ⟨h.1.symm, h.2.symm⟩
    all_goals exact h⟩
  loopless := ⟨fun a h => by
    cases a <;> simp only [HAdj] at h
    exact G.loopless.irrefl _ h.2⟩

private lemma finite_nbr_wf {V : Type} (G : SimpleGraph V) (bias : V → Bool → ℕ)
    (i : Fin 3) (v : V) (k : ℕ) :
    ((HGraph G bias).neighborSet (.wf i v k)).Finite := by
  have hsub : (HGraph G bias).neighborSet (.wf i v k) ⊆
      {.copy i v, .vf i v k 0, .vf i v k 1, .vf i v k 2} := by
    intro z hz
    cases z with
    | copy j w =>
      rcases hz with ⟨rfl, rfl, _⟩; simp
    | vf j w l r =>
      rcases hz with ⟨rfl, rfl, rfl⟩
      fin_cases r <;> simp
    | _ => exact hz.elim
  exact (Set.toFinite _).subset hsub

private lemma finite_nbr_vf {V : Type} (G : SimpleGraph V) (bias : V → Bool → ℕ)
    (i : Fin 3) (v : V) (k : ℕ) (r : Fin 3) :
    ((HGraph G bias).neighborSet (.vf i v k r)).Finite := by
  have hsub : (HGraph G bias).neighborSet (.vf i v k r) ⊆
      {.wf i v k, .pole 0, .pole 1, .pole 2} := by
    intro z hz
    cases z with
    | wf j w l =>
      rcases hz with ⟨rfl, rfl, rfl⟩; simp
    | pole j =>
      fin_cases j <;> simp
    | _ => exact hz.elim
  exact (Set.toFinite _).subset hsub

private lemma finite_nbr_xt {V : Type} (G : SimpleGraph V) (bias : V → Bool → ℕ)
    (i : Fin 3) (v : V) (k : ℕ) :
    ((HGraph G bias).neighborSet (.xt i v k)).Finite := by
  have hsub : (HGraph G bias).neighborSet (.xt i v k) ⊆
      {.copy i v, .wt i v k 0, .wt i v k 1} := by
    intro z hz
    cases z with
    | copy j w =>
      rcases hz with ⟨rfl, rfl, _⟩; simp
    | wt j w l b =>
      rcases hz with ⟨rfl, rfl, rfl⟩
      fin_cases b <;> simp
    | _ => exact hz.elim
  exact (Set.toFinite _).subset hsub

private lemma finite_nbr_wt {V : Type} (G : SimpleGraph V) (bias : V → Bool → ℕ)
    (i : Fin 3) (v : V) (k : ℕ) (b : Fin 2) :
    ((HGraph G bias).neighborSet (.wt i v k b)).Finite := by
  have hsub : (HGraph G bias).neighborSet (.wt i v k b) ⊆
      {.xt i v k, .vt i v k b 0, .vt i v k b 1, .vt i v k b 2} := by
    intro z hz
    cases z with
    | xt j w l =>
      rcases hz with ⟨rfl, rfl, rfl⟩; simp
    | vt j w l b' r =>
      rcases hz with ⟨rfl, rfl, rfl, rfl⟩
      fin_cases r <;> simp
    | _ => exact hz.elim
  exact (Set.toFinite _).subset hsub

private lemma finite_nbr_vt {V : Type} (G : SimpleGraph V) (bias : V → Bool → ℕ)
    (i : Fin 3) (v : V) (k : ℕ) (b : Fin 2) (r : Fin 3) :
    ((HGraph G bias).neighborSet (.vt i v k b r)).Finite := by
  have hsub : (HGraph G bias).neighborSet (.vt i v k b r) ⊆
      {.wt i v k b, .pole 0, .pole 1, .pole 2} := by
    intro z hz
    cases z with
    | wt j w l b' =>
      rcases hz with ⟨rfl, rfl, rfl, rfl⟩; simp
    | pole j =>
      fin_cases j <;> simp
    | _ => exact hz.elim
  exact (Set.toFinite _).subset hsub

private lemma no_core_H {V : Type} (G : SimpleGraph V) (bias : V → Bool → ℕ)
    (hNoCore : ∀ S : Set V, S.Nonempty → ∃ v ∈ S, (G.neighborSet v ∩ S).Finite)
    (S : Set (W V)) (hS : S.Nonempty) :
    ∃ z ∈ S, ((HGraph G bias).neighborSet z ∩ S).Finite := by
  by_cases hfin : ∃ z ∈ S, ((HGraph G bias).neighborSet z).Finite
  · rcases hfin with ⟨z, hzS, hzfin⟩
    exact ⟨z, hzS, hzfin.subset Set.inter_subset_left⟩
  · by_cases hcopy : ∃ i v, W.copy i v ∈ S
    · rcases hcopy with ⟨i, v₀, hv₀⟩
      let Si : Set V := {v : V | W.copy i v ∈ S}
      obtain ⟨v, hvSi, hvfin⟩ := hNoCore Si ⟨v₀, hv₀⟩
      refine ⟨.copy i v, hvSi, ?_⟩
      have hsub : (HGraph G bias).neighborSet (.copy i v) ∩ S ⊆
          (W.copy i '' (G.neighborSet v ∩ Si)) ∪
          ((fun k : Fin (bias v false) => W.wf i v k.1) '' Set.univ) ∪
          ((fun k : Fin (bias v true) => W.xt i v k.1) '' Set.univ) := by
        rintro z ⟨hzadj, hzS⟩
        cases z with
        | copy j w =>
          rcases hzadj with ⟨rfl, hadj⟩
          exact Or.inl (Or.inl ⟨w, ⟨hadj, hzS⟩, rfl⟩)
        | wf j w k =>
          rcases hzadj with ⟨rfl, rfl, hk⟩
          exact Or.inl (Or.inr ⟨⟨k, hk⟩, Set.mem_univ _, rfl⟩)
        | xt j w k =>
          rcases hzadj with ⟨rfl, rfl, hk⟩
          exact Or.inr ⟨⟨k, hk⟩, Set.mem_univ _, rfl⟩
        | _ => exact hzadj.elim
      exact ((hvfin.image _).union ((Set.finite_univ).image _)).union ((Set.finite_univ).image _)
        |>.subset hsub
    · -- S contains no finite-nbr vertex and no copy vertex, so S ⊆ {pole 0, pole 1, pole 2}
      obtain ⟨z₀, hz₀⟩ := hS
      have hSsub : S ⊆ {.pole 0, .pole 1, .pole 2} := by
        intro z hz
        cases z with
        | copy i v => exact absurd ⟨i, v, hz⟩ hcopy
        | pole i => fin_cases i <;> simp
        | wf i v k => exact absurd ⟨_, hz, finite_nbr_wf G bias i v k⟩ hfin
        | vf i v k r => exact absurd ⟨_, hz, finite_nbr_vf G bias i v k r⟩ hfin
        | xt i v k => exact absurd ⟨_, hz, finite_nbr_xt G bias i v k⟩ hfin
        | wt i v k b => exact absurd ⟨_, hz, finite_nbr_wt G bias i v k b⟩ hfin
        | vt i v k b r => exact absurd ⟨_, hz, finite_nbr_vt G bias i v k b r⟩ hfin
      exact ⟨z₀, hz₀, ((Set.toFinite _).subset hSsub).subset Set.inter_subset_right⟩

private lemma force_opposite {X : Type} {H : SimpleGraph X} {d : X → Bool}
    (hd : IsUnfriendly H d) (z : X) (α : Bool)
    (A B : Finset X)
    (hsub : ∀ w, H.Adj z w → w ∈ A ∨ w ∈ B)
    (hAadj : ∀ w ∈ A, H.Adj z w)
    (hAcol : ∀ w ∈ A, d w = α)
    (hlt : B.card < A.card) :
    d z = !α := by
  by_contra hne
  have hdz : d z = α := by cases h : d z <;> cases α <;> simp_all
  have hleA : (A.card : Cardinal) ≤ Cardinal.mk {w : X // H.Adj z w ∧ d w = d z} := by
    rw [← Cardinal.mk_coe_finset]
    refine Cardinal.mk_le_of_injective
      (f := fun a : {x // x ∈ A} => ⟨a.1, hAadj a.1 a.2, (hAcol a.1 a.2).trans hdz.symm⟩) ?_
    intro x y h
    exact Subtype.ext (Subtype.mk.inj h)
  have hleB : Cardinal.mk {w : X // H.Adj z w ∧ d w ≠ d z} ≤ (B.card : Cardinal) := by
    rw [← Cardinal.mk_coe_finset]
    refine Cardinal.mk_le_of_injective (f := fun w => ⟨w.1, ?_⟩) ?_
    · rcases hsub w.1 w.2.1 with hA | hB
      · exact absurd ((hAcol w.1 hA).trans hdz.symm) w.2.2
      · exact hB
    · intro x y h
      exact Subtype.ext (Subtype.mk.inj h)
  have hcard : (A.card : Cardinal) ≤ (B.card : Cardinal) := (hleA.trans (hd z)).trans hleB
  have hnat : A.card ≤ B.card := Nat.cast_le.mp hcard
  omega

private lemma exists_majority_pole {V : Type} (d : W V → Bool) :
    ∃ (i : Fin 3) (α : Bool), ∀ j : Fin 3, j ≠ i → d (.pole j) = α := by
  cases h0 : d (.pole 0) <;> cases h1 : d (.pole 1) <;> cases h2 : d (.pole 2)
  · exact ⟨0, false, fun j hj => by fin_cases j <;> simp_all⟩
  · exact ⟨2, false, fun j hj => by fin_cases j <;> simp_all⟩
  · exact ⟨1, false, fun j hj => by fin_cases j <;> simp_all⟩
  · exact ⟨0, true, fun j hj => by fin_cases j <;> simp_all⟩
  · exact ⟨0, false, fun j hj => by fin_cases j <;> simp_all⟩
  · exact ⟨1, true, fun j hj => by fin_cases j <;> simp_all⟩
  · exact ⟨2, true, fun j hj => by fin_cases j <;> simp_all⟩
  · exact ⟨0, true, fun j hj => by fin_cases j <;> simp_all⟩

private lemma two_other_poles (i : Fin 3) :
    ∃ j₁ j₂ : Fin 3, j₁ ≠ j₂ ∧ j₁ ≠ i ∧ j₂ ≠ i ∧ ∀ j : Fin 3, j ≠ i → j = j₁ ∨ j = j₂ := by
  fin_cases i
  · exact ⟨1, 2, by decide, by decide, by decide, fun j hj => by fin_cases j <;> simp_all⟩
  · exact ⟨0, 2, by decide, by decide, by decide, fun j hj => by fin_cases j <;> simp_all⟩
  · exact ⟨0, 1, by decide, by decide, by decide, fun j hj => by fin_cases j <;> simp_all⟩

private lemma bool_xor_eq_iff (α x y : Bool) :
    (if α then !x else x) = y ↔ x = (if α then !y else y) := by
  cases α <;> cases x <;> cases y <;> decide

private lemma bool_ne_iff_not (a b : Bool) : a ≠ b ↔ a = !b := by
  cases a <;> cases b <;> decide

theorem unfriendly_H2 : OMA.R_opg_unfriendly_partitions_R2_H2_R1.H2 := by
  classical
  intro V _ G hNoCore bias
  refine ⟨W V, HGraph G bias, countable_W V, no_core_H G bias hNoCore, ?_⟩
  intro d hd
  obtain ⟨i, α, hpoles⟩ := exists_majority_pole d
  obtain ⟨j₁, j₂, hj12, hj1i, hj2i, hjall⟩ := two_other_poles i
  have hp1 : d (.pole j₁) = α := hpoles j₁ hj1i
  have hp2 : d (.pole j₂) = α := hpoles j₂ hj2i
  -- Layer 1: vf i v k r has color !α
  have hdvf : ∀ v k r, d (.vf i v k r) = !α := by
    intro v k r
    let A : Finset (W V) := {.pole j₁, .pole j₂}
    let B : Finset (W V) := {.wf i v k}
    have hAcard : A.card = 2 := Finset.card_pair (fun h => hj12 (W.pole.inj h))
    have hBcard : B.card = 1 := Finset.card_singleton _
    apply force_opposite hd (.vf i v k r) α A B
    · intro z hz
      cases z with
      | wf j' w l =>
        rcases hz with ⟨rfl, rfl, rfl⟩
        exact Or.inr (Finset.mem_singleton_self _)
      | pole j =>
        rcases hjall j hz with rfl | rfl
        · exact Or.inl (by simp [A])
        · exact Or.inl (by simp [A])
      | _ => exact hz.elim
    · intro z hz
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hj1i
      · exact hj2i
    · intro z hz
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · omega
  -- Layer 2: wf i v k has color α
  have hdwf : ∀ v k, d (.wf i v k) = α := by
    intro v k
    let A : Finset (W V) := {.vf i v k 0, .vf i v k 1, .vf i v k 2}
    let B : Finset (W V) := {.copy i v}
    have hAcard : A.card = 3 := by
      have h01 : W.vf i v k 0 ≠ W.vf i v k 1 := fun h => by cases h
      have h02 : W.vf i v k 0 ≠ W.vf i v k 2 := fun h => by cases h
      have h12 : W.vf i v k 1 ≠ W.vf i v k 2 := fun h => by cases h
      simp [A, h01, h02, h12]
    have hBcard : B.card = 1 := Finset.card_singleton _
    have hres : d (.wf i v k) = !(!α) := by
      apply force_opposite hd (.wf i v k) (!α) A B
      · intro z hz
        cases z with
        | copy j w =>
          rcases hz with ⟨rfl, rfl, _⟩
          exact Or.inr (Finset.mem_singleton_self _)
        | vf j w l r =>
          rcases hz with ⟨rfl, rfl, rfl⟩
          fin_cases r <;> simp [A]
        | _ => exact hz.elim
      · intro z hz
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
      · intro z hz
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> exact hdvf v k _
      · omega
    simpa using hres
  -- Layer 3: vt i v k b r has color !α
  have hdvt : ∀ v k b r, d (.vt i v k b r) = !α := by
    intro v k b r
    let A : Finset (W V) := {.pole j₁, .pole j₂}
    let B : Finset (W V) := {.wt i v k b}
    have hAcard : A.card = 2 := Finset.card_pair (fun h => hj12 (W.pole.inj h))
    have hBcard : B.card = 1 := Finset.card_singleton _
    apply force_opposite hd (.vt i v k b r) α A B
    · intro z hz
      cases z with
      | wt j' w l b' =>
        rcases hz with ⟨rfl, rfl, rfl, rfl⟩
        exact Or.inr (Finset.mem_singleton_self _)
      | pole j =>
        rcases hjall j hz with rfl | rfl
        · exact Or.inl (by simp [A])
        · exact Or.inl (by simp [A])
      | _ => exact hz.elim
    · intro z hz
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hj1i
      · exact hj2i
    · intro z hz
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · omega
  -- Layer 4: wt i v k b has color α
  have hdwt : ∀ v k b, d (.wt i v k b) = α := by
    intro v k b
    let A : Finset (W V) := {.vt i v k b 0, .vt i v k b 1, .vt i v k b 2}
    let B : Finset (W V) := {.xt i v k}
    have hAcard : A.card = 3 := by
      have h01 : W.vt i v k b 0 ≠ W.vt i v k b 1 := fun h => by cases h
      have h02 : W.vt i v k b 0 ≠ W.vt i v k b 2 := fun h => by cases h
      have h12 : W.vt i v k b 1 ≠ W.vt i v k b 2 := fun h => by cases h
      simp [A, h01, h02, h12]
    have hBcard : B.card = 1 := Finset.card_singleton _
    have hres : d (.wt i v k b) = !(!α) := by
      apply force_opposite hd (.wt i v k b) (!α) A B
      · intro z hz
        cases z with
        | xt j w l =>
          rcases hz with ⟨rfl, rfl, rfl⟩
          exact Or.inr (Finset.mem_singleton_self _)
        | vt j w l b' r =>
          rcases hz with ⟨rfl, rfl, rfl, rfl⟩
          fin_cases r <;> simp [A]
        | _ => exact hz.elim
      · intro z hz
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩
      · intro z hz
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> exact hdvt v k b _
      · omega
    simpa using hres
  -- Layer 5: xt i v k has color !α
  have hdxt : ∀ v k, d (.xt i v k) = !α := by
    intro v k
    let A : Finset (W V) := {.wt i v k 0, .wt i v k 1}
    let B : Finset (W V) := {.copy i v}
    have hAcard : A.card = 2 := Finset.card_pair (fun h => by cases h)
    have hBcard : B.card = 1 := Finset.card_singleton _
    apply force_opposite hd (.xt i v k) α A B
    · intro z hz
      cases z with
      | copy j w =>
        rcases hz with ⟨rfl, rfl, _⟩
        exact Or.inr (Finset.mem_singleton_self _)
      | wt j w l b =>
        rcases hz with ⟨rfl, rfl, rfl⟩
        fin_cases b <;> simp [A]
      | _ => exact hz.elim
    · intro z hz
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
    · intro z hz
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact hdwt v k _
    · omega
  -- Define induced coloring c on V
  let c : V → Bool := fun v => if α then !(d (.copy i v)) else d (.copy i v)
  have hcol_card : ∀ (v : V) (t : Bool),
      Cardinal.mk {z : W V // (HGraph G bias).Adj (.copy i v) z ∧ d z = (if α then !t else t)} =
      Cardinal.mk {w : V // G.Adj v w ∧ c w = t} + (bias v t : Cardinal) := by
    intro v t
    have hsum : Cardinal.mk ({w : V // G.Adj v w ∧ c w = t} ⊕ Fin (bias v t)) =
        Cardinal.mk {w : V // G.Adj v w ∧ c w = t} + (bias v t : Cardinal) := by
      simp only [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.mk_fintype, Fintype.card_fin]
    rw [← hsum]
    refine Cardinal.mk_congr ?_
    refine
      { toFun := fun ⟨z, hadj, hdz⟩ =>
          match z, hadj, hdz with
          | .copy j w, ⟨hij, hGw⟩, hdz =>
            Sum.inl ⟨w, hGw, (bool_xor_eq_iff α (d (.copy i w)) t).mpr (hij ▸ hdz)⟩
          | .wf j w k, ⟨hij, hvw, hk⟩, hdz =>
            match t, hdz with
            | false, _ => Sum.inr ⟨k, hk⟩
            | true, hdz =>
              False.elim (by
                have hdz' : d (.wf i v k) = (if α then !true else true) := hij ▸ hvw ▸ hdz
                rw [hdwf v k] at hdz'
                cases α <;> simp at hdz')
          | .xt j w k, ⟨hij, hvw, hk⟩, hdz =>
            match t, hdz with
            | true, _ => Sum.inr ⟨k, hk⟩
            | false, hdz =>
              False.elim (by
                have hdz' : d (.xt i v k) = (if α then !false else false) := hij ▸ hvw ▸ hdz
                rw [hdxt v k] at hdz'
                cases α <;> simp at hdz')
          | .pole _, hadj, _ => False.elim hadj
          | .vf _ _ _ _, hadj, _ => False.elim hadj
          | .wt _ _ _ _, hadj, _ => False.elim hadj
          | .vt _ _ _ _ _, hadj, _ => False.elim hadj
        invFun := fun s =>
          match s with
          | Sum.inl ⟨w, hGw, hcw⟩ =>
            ⟨.copy i w, ⟨rfl, hGw⟩, (bool_xor_eq_iff α (d (.copy i w)) t).mp hcw⟩
          | Sum.inr ⟨k, hk⟩ =>
            match t, hk with
            | false, hk => ⟨.wf i v k, ⟨rfl, rfl, hk⟩, by rw [hdwf v k]; cases α <;> rfl⟩
            | true, hk => ⟨.xt i v k, ⟨rfl, rfl, hk⟩, by rw [hdxt v k]; cases α <;> rfl⟩
        left_inv := by
          rintro ⟨z, hadj, hdz⟩
          cases z with
          | copy j w =>
            rcases hadj with ⟨rfl, hGw⟩; rfl
          | wf j w k =>
            rcases hadj with ⟨rfl, rfl, hk⟩
            cases t
            · rfl
            · exfalso; rw [hdwf v k] at hdz; cases α <;> simp at hdz
          | xt j w k =>
            rcases hadj with ⟨rfl, rfl, hk⟩
            cases t
            · exfalso; rw [hdxt v k] at hdz; cases α <;> simp at hdz
            · rfl
          | pole _ => exact hadj.elim
          | vf _ _ _ _ => exact hadj.elim
          | wt _ _ _ _ => exact hadj.elim
          | vt _ _ _ _ _ => exact hadj.elim
        right_inv := by
          rintro (⟨w, hGw, hcw⟩ | ⟨k, hk⟩)
          · rfl
          · cases t <;> rfl }
  refine ⟨c, fun v => ?_⟩
  have h1 : (if α then !(c v) else c v) = d (.copy i v) := by
    dsimp only [c]; cases α <;> cases d (.copy i v) <;> rfl
  have h2 : (if α then !(!(c v)) else !(c v)) = !(d (.copy i v)) := by
    dsimp only [c]; cases α <;> cases d (.copy i v) <;> rfl
  have hLHS := hcol_card v (c v)
  rw [h1] at hLHS
  have hRHS := hcol_card v (!(c v))
  rw [h2] at hRHS
  rw [← hLHS, ← hRHS]
  have hne_eq : {z : W V // (HGraph G bias).Adj (.copy i v) z ∧ d z ≠ d (.copy i v)} =
      {z : W V // (HGraph G bias).Adj (.copy i v) z ∧ d z = !(d (.copy i v))} := by
    congr 1; ext z; simp only [bool_ne_iff_not]
  have hhd := hd (.copy i v)
  rw [hne_eq] at hhd
  exact hhd

end UnfriendlyBiasProof

theorem OMA.solution : OMA.R_opg_unfriendly_partitions_R2_H2_R1.H2 :=
  UnfriendlyBiasProof.unfriendly_H2
