import OMAStatements.S_mo_309644
import Mathlib

/-!
Part 1: the stages increase, and once two consecutive stages agree all later ones do; for infinite
types any finitely many inputs from the union lie in a common stage, so the union is closed.
Part 2: on `Fin 3`, with unary maps f : {0} ↦ {0,1}, {0,2} ↦ {1,2} and g : {0,1} ↦ {0,2},
{1,2} ↦ univ (identity elsewhere), f stops at stage 1 and g at stage 0, but jointly the stages
grow at each of the steps 1, 2, 3, 4.
Part 3: on `Unit`, both ∅ (via a constant map of arity 0) and univ are obtainable.
-/

open OMA.S_mo_309644 Set in
theorem OMA.solution : type_of% @OMA.S_mo_309644.main := by
  classical
  have hst : ∀ {α : Type} (step : Set (Set α) → Set (Set α)) (j : ℕ),
      stage step (j + 1) = stage step j ∪ step (stage step j) := fun _ _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · intro α n f
    have hstab : ∀ j, stage (outputs f) (j + 1) = stage (outputs f) j →
        ∀ m, j ≤ m → stage (outputs f) m = stage (outputs f) j := by
      intro j h m hm
      induction m, hm using Nat.le_induction with
      | base => rfl
      | succ m hjm ih => rw [hst _ m, ih, ← hst _ j, h]
    by_cases hfin : Finite α
    · have hni : ¬ Infinite α := not_infinite_iff_finite.2 hfin
      unfold terminates
      constructor
      · rintro (⟨-, j, hj, h⟩ | ⟨hinf, -⟩)
        · right
          rw [hstab j h _ (by omega), hstab j h _ hj]
        · exact absurd hinf hni
      · rintro (hinf | h)
        · exact absurd hinf hni
        · exact Or.inl ⟨hfin, _, le_rfl, h⟩
    · have hinf : Infinite α := not_finite_iff_infinite.1 hfin
      refine iff_of_true (Or.inr ⟨hinf, ?_⟩) (Or.inl hinf)
      have hmono : Monotone (stage (outputs f)) := monotone_nat_of_le_succ fun j => by
        rw [hst _ j]
        exact subset_union_left
      rintro v ⟨z, hz, rfl⟩
      choose J hJ using fun i => mem_iUnion.1 (hz i)
      refine mem_iUnion.2 ⟨Finset.univ.sup J + 1, ?_⟩
      rw [hst _ _]
      exact mem_union_right _ ⟨z, fun i => hmono (Finset.le_sup (f := J) (Finset.mem_univ i))
        (hJ i), rfl⟩
  · intro H
    have hne : ∀ (s t : Set (Fin 3)) (x : Fin 3), x ∈ s → x ∉ t → s ≠ t :=
      fun s t x hs ht h => ht (h ▸ hs)
    have sp : ∀ (a x y : Fin 3), x ≠ y → ∀ t : Set (Fin 3), x ∈ t → y ∈ t →
        ({a} : Set (Fin 3)) ≠ t := by
      intro a x y hxy t hx hy h
      rw [← h, mem_singleton_iff] at hx hy
      exact hxy (hx.trans hy.symm)
    have hseed : ∀ s : Set (Fin 3), s ∈ seed (Fin 3) ↔ ∃ a, s = {a} :=
      fun s => ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩
    have n10 : ({0, 1} : Set (Fin 3)) ≠ {0} := hne _ _ 1 (by simp) (by simp)
    have n12 : ({0, 1} : Set (Fin 3)) ≠ {0, 2} := hne _ _ 1 (by simp) (by simp)
    have n20 : ({0, 2} : Set (Fin 3)) ≠ {0} := hne _ _ 2 (by simp) (by simp)
    have n21 : ({0, 2} : Set (Fin 3)) ≠ {0, 1} := hne _ _ 2 (by simp) (by simp)
    have n23 : ({0, 2} : Set (Fin 3)) ≠ {1, 2} := hne _ _ 0 (by simp) (by simp)
    have n30 : ({1, 2} : Set (Fin 3)) ≠ {0} := hne _ _ 1 (by simp) (by simp)
    have n31 : ({1, 2} : Set (Fin 3)) ≠ {0, 1} := hne _ _ 2 (by simp) (by simp)
    have n32 : ({1, 2} : Set (Fin 3)) ≠ {0, 2} := hne _ _ 1 (by simp) (by simp)
    have n40 : (univ : Set (Fin 3)) ≠ {0} := hne _ _ 1 (by simp) (by simp)
    have n41 : (univ : Set (Fin 3)) ≠ {0, 1} := hne _ _ 2 (by simp) (by simp)
    have n42 : (univ : Set (Fin 3)) ≠ {0, 2} := hne _ _ 1 (by simp) (by simp)
    have n43 : (univ : Set (Fin 3)) ≠ {1, 2} := hne _ _ 0 (by simp) (by simp)
    have s01 : ∀ a : Fin 3, ({a} : Set (Fin 3)) ≠ {0, 1} := fun a => sp a 0 1 (by simp) _ (by simp) (by simp)
    have s02 : ∀ a : Fin 3, ({a} : Set (Fin 3)) ≠ {0, 2} := fun a => sp a 0 2 (by simp) _ (by simp) (by simp)
    have s12 : ∀ a : Fin 3, ({a} : Set (Fin 3)) ≠ {1, 2} := fun a => sp a 1 2 (by simp) _ (by simp) (by simp)
    have s4 : ∀ a : Fin 3, ({a} : Set (Fin 3)) ≠ univ := fun a => sp a 0 1 (by simp) _ (by simp) (by simp)
    obtain ⟨φf, hφf⟩ : ∃ φ : Set (Fin 3) → Set (Fin 3),
        ∀ s, φ s = if s = {0} then {0, 1} else if s = {0, 2} then {1, 2} else s := ⟨_, fun _ => rfl⟩
    obtain ⟨φg, hφg⟩ : ∃ φ : Set (Fin 3) → Set (Fin 3),
        ∀ s, φ s = if s = {0, 1} then {0, 2} else if s = {1, 2} then univ else s := ⟨_, fun _ => rfl⟩
    have hf0 : φf {0} = {0, 1} := by rw [hφf, if_pos rfl]
    have hf2 : φf {0, 2} = {1, 2} := by rw [hφf, if_neg n20, if_pos rfl]
    have hfo : ∀ s, s ≠ {0} → s ≠ {0, 2} → φf s = s := by
      intro s h1 h2
      rw [hφf, if_neg h1, if_neg h2]
    have hg1 : φg {0, 1} = {0, 2} := by rw [hφg, if_pos rfl]
    have hg3 : φg {1, 2} = univ := by rw [hφg, if_neg n31, if_pos rfl]
    have hgo : ∀ s, s ≠ {0, 1} → s ≠ {1, 2} → φg s = s := by
      intro s h1 h2
      rw [hφg, if_neg h1, if_neg h2]
    have hout : ∀ (φ : Set (Fin 3) → Set (Fin 3)) (S : Set (Set (Fin 3))),
        outputs (fun z : Fin 1 → Set (Fin 3) => φ (z 0)) S = φ '' S := by
      intro φ S
      ext v
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z 0, hz 0, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨fun _ => s, fun _ => hs, rfl⟩
    obtain ⟨F, hF⟩ : ∃ F : (Fin 1 → Set (Fin 3)) → Set (Fin 3), ∀ S, outputs F S = φf '' S :=
      ⟨_, hout φf⟩
    obtain ⟨G, hG⟩ : ∃ G : (Fin 1 → Set (Fin 3)) → Set (Fin 3), ∀ S, outputs G S = φg '' S :=
      ⟨_, hout φg⟩
    have hcard : Nat.card (Fin 3) = 3 := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    have htF : terminates (outputs F) := by
      refine Or.inl ⟨inferInstance, 1, by omega, ?_⟩
      have hS1 : stage (outputs F) 1 = seed (Fin 3) ∪ φf '' seed (Fin 3) := by
        rw [← hF]
        rfl
      have h01 : ({0, 1} : Set (Fin 3)) ∈ stage (outputs F) 1 := by
        rw [hS1]
        exact mem_union_right _ ⟨{0}, ⟨0, rfl⟩, hf0⟩
      have hsa : ∀ a : Fin 3, ({a} : Set (Fin 3)) ∈ stage (outputs F) 1 := fun a => by
        rw [hS1]
        exact mem_union_left _ ⟨a, rfl⟩
      have hφa : ∀ a : Fin 3, φf {a} = {0, 1} ∨ φf {a} = {a} := by
        intro a
        by_cases ha : ({a} : Set (Fin 3)) = {0}
        · rw [ha, hf0]
          exact Or.inl rfl
        · exact Or.inr (hfo _ ha (s02 a))
      have h11 : φf {0, 1} = {0, 1} := hfo _ n10 n12
      rw [hst _ 1, hF]
      refine union_eq_left.2 ?_
      rintro _ ⟨s, hs, rfl⟩
      rw [hS1] at hs
      rcases hs with hs | ⟨t, ht, rfl⟩
      · obtain ⟨a, rfl⟩ := (hseed s).1 hs
        rcases hφa a with h | h <;> rw [h]
        · exact h01
        · exact hsa a
      · obtain ⟨a, rfl⟩ := (hseed t).1 ht
        rcases hφa a with h | h <;> rw [h]
        · rw [h11]
          exact h01
        · rcases hφa a with h' | h' <;> rw [h']
          · exact h01
          · exact hsa a
    have htG : terminates (outputs G) := by
      refine Or.inl ⟨inferInstance, 0, by omega, ?_⟩
      rw [hst _ 0, hG]
      refine union_eq_left.2 ?_
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨a, rfl⟩ := (hseed s).1 hs
      rw [hgo _ (s01 a) (s12 a)]
      exact hs
    have hJ : ∀ S, joint F G S = φf '' S ∪ φg '' S := fun S => by
      unfold joint
      rw [hF, hG]
    let Q : ℕ → Set (Fin 3) → Prop := fun j s => (∃ a, s = {a}) ∨ (s = {0, 1} ∧ 1 ≤ j) ∨
      (s = {0, 2} ∧ 2 ≤ j) ∨ (s = {1, 2} ∧ 3 ≤ j) ∨ (s = univ ∧ 4 ≤ j)
    have hQ : ∀ j, ∀ s ∈ stage (joint F G) j, Q j s := by
      intro j
      induction j with
      | zero => exact fun s hs => Or.inl ((hseed s).1 hs)
      | succ j ih =>
        intro s hs
        rw [hst, hJ] at hs
        rcases hs with hs | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
        · rcases ih s hs with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨h1, by omega⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, by omega⟩)))
        · rcases ih t ht with ⟨a, rfl⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
          · by_cases ha : ({a} : Set (Fin 3)) = {0}
            · rw [ha, hf0]
              exact Or.inr (Or.inl ⟨rfl, by omega⟩)
            · rw [hfo _ ha (s02 a)]
              exact Or.inl ⟨a, rfl⟩
          · rw [hfo _ n10 n12]
            exact Or.inr (Or.inl ⟨rfl, by omega⟩)
          · rw [hf2]
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩)))
          · rw [hfo _ n30 n32]
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩)))
          · rw [hfo _ n40 n42]
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩)))
        · rcases ih t ht with ⟨a, rfl⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
          · rw [hgo _ (s01 a) (s12 a)]
            exact Or.inl ⟨a, rfl⟩
          · rw [hg1]
            exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))
          · rw [hgo _ n21 n23]
            exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))
          · rw [hg3]
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩)))
          · rw [hgo _ n41 n43]
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩)))
    have stepf : ∀ j s, s ∈ stage (joint F G) j → φf s ∈ stage (joint F G) (j + 1) := by
      intro j s h
      rw [hst, hJ]
      exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _ h))
    have stepg : ∀ j s, s ∈ stage (joint F G) j → φg s ∈ stage (joint F G) (j + 1) := by
      intro j s h
      rw [hst, hJ]
      exact mem_union_right _ (mem_union_right _ (mem_image_of_mem _ h))
    have m1 : ({0, 1} : Set (Fin 3)) ∈ stage (joint F G) 1 := by
      rw [← hf0]
      exact stepf 0 _ ⟨0, rfl⟩
    have m2 : ({0, 2} : Set (Fin 3)) ∈ stage (joint F G) 2 := by
      rw [← hg1]
      exact stepg 1 _ m1
    have m3 : ({1, 2} : Set (Fin 3)) ∈ stage (joint F G) 3 := by
      rw [← hf2]
      exact stepf 2 _ m2
    have m4 : (univ : Set (Fin 3)) ∈ stage (joint F G) 4 := by
      rw [← hg3]
      exact stepg 3 _ m3
    have nm0 : ({0, 1} : Set (Fin 3)) ∉ stage (joint F G) 0 := fun h => by
      rcases hQ 0 _ h with ⟨a, ha⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩
      · exact s01 a ha.symm
      all_goals omega
    have nm1 : ({0, 2} : Set (Fin 3)) ∉ stage (joint F G) 1 := fun h => by
      rcases hQ 1 _ h with ⟨a, ha⟩ | ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩
      · exact s02 a ha.symm
      · exact n21 h1
      all_goals omega
    have nm2 : ({1, 2} : Set (Fin 3)) ∉ stage (joint F G) 2 := fun h => by
      rcases hQ 2 _ h with ⟨a, ha⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨-, h2⟩
      · exact s12 a ha.symm
      · exact n31 h1
      · exact n32 h1
      all_goals omega
    have nm3 : (univ : Set (Fin 3)) ∉ stage (joint F G) 3 := fun h => by
      rcases hQ 3 _ h with ⟨a, ha⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h2⟩
      · exact s4 a ha.symm
      · exact n41 h1
      · exact n42 h1
      · exact n43 h1
      · omega
    rcases H (Fin 3) 1 1 F G htF htG with ⟨-, j, hj, heq⟩ | ⟨hinf, -⟩
    · rw [hcard] at hj
      interval_cases j
      · exact nm0 (by rw [← heq]; exact m1)
      · exact nm1 (by rw [← heq]; exact m2)
      · exact nm2 (by rw [← heq]; exact m3)
      · exact nm3 (by rw [← heq]; exact m4)
    · exact not_infinite_iff_finite.2 inferInstance hinf
  · intro H
    have hterm : terminates (outputs (fun _ : Fin 0 → Set Unit => (∅ : Set Unit))) := by
      refine Or.inl ⟨inferInstance, 1, by simp, ?_⟩
      rw [hst _ 1]
      refine union_eq_left.2 ?_
      rintro _ ⟨z, -, rfl⟩
      rw [hst _ 0]
      exact mem_union_right _ ⟨z, fun i => i.elim0, rfl⟩
    have hE : (∅ : Set Unit) ∈ obtainable Unit := by
      refine ⟨0, fun _ => ∅, hterm, 1, ?_⟩
      rw [hst _ 0]
      exact mem_union_right _ ⟨Fin.elim0, fun i => i.elim0, rfl⟩
    have hU : (univ : Set Unit) ∈ obtainable Unit :=
      ⟨0, fun _ => ∅, hterm, 0, (), eq_univ_of_forall fun x => mem_singleton_iff.2 (Subsingleton.elim x ())⟩
    have h1 : Cardinal.mk (obtainable Unit) ≤ 1 := by
      rw [H Unit, Cardinal.mk_eq_one Unit]
    exact empty_ne_univ (Cardinal.mk_le_one_iff_set_subsingleton.1 h1 hE hU)
