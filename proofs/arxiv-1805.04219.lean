import OMAStatements.S_arxiv_1805_04219
import Mathlib

/-!
The forward map sends an ultrametric `d` to the family `a ↦ {(x, y) | d x y ≤ a}`.
It is injective (take `a = d x y` and `a = d' x y`) and surjective: for a family `R`
the distance `D x y` is the meet of all `a` with `R a x y` (finite since `L` is finite),
and `D x y ≤ a ↔ R a x y` by meet preservation. The second claim then reduces to
`le_antisymm` and `zero_iff`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_04219.main := by
  intro L _ _ _
  have key : ∀ (X : Type _), ∃ T : OMA.S_arxiv_1805_04219.Ultra L X →
      OMA.S_arxiv_1805_04219.EqFamily L X, Function.Bijective T ∧
      ∀ d a x y, (T d).rel a x y ↔ d.dist x y ≤ a := by
    intro X
    refine ⟨fun d =>
      { rel := fun a => ⟨fun x y => d.dist x y ≤ a,
          ⟨fun x => by rw [(d.zero_iff x x).2 rfl]; exact bot_le,
           fun h => by rw [d.symm]; exact h,
           fun h1 h2 => le_trans (d.triangle _ _ _) (sup_le h1 h2)⟩⟩
        meet_rel := fun a b => Setoid.ext fun x y => by
          show d.dist x y ≤ a ⊓ b ↔ d.dist x y ≤ a ∧ d.dist x y ≤ b
          exact le_inf_iff
        bot_rel := Setoid.ext fun x y => by
          show d.dist x y ≤ ⊥ ↔ x = y
          rw [le_bot_iff]
          exact d.zero_iff x y
        top_rel := Setoid.ext fun x y => by
          show d.dist x y ≤ ⊤ ↔ True
          exact iff_true_intro le_top }, ⟨?_, ?_⟩, fun d a x y => Iff.rfl⟩
    · intro d d' h
      have hd : ∀ x y, d.dist x y = d'.dist x y := by
        intro x y
        have e1 : d.dist x y ≤ d.dist x y ↔ d'.dist x y ≤ d.dist x y :=
          iff_of_eq (congrArg (fun F : OMA.S_arxiv_1805_04219.EqFamily L X =>
            (F.rel (d.dist x y)) x y) h)
        have e2 : d.dist x y ≤ d'.dist x y ↔ d'.dist x y ≤ d'.dist x y :=
          iff_of_eq (congrArg (fun F : OMA.S_arxiv_1805_04219.EqFamily L X =>
            (F.rel (d'.dist x y)) x y) h)
        exact le_antisymm (e2.mpr le_rfl) (e1.mp le_rfl)
      obtain ⟨D, _, _, _⟩ := d
      obtain ⟨D', _, _, _⟩ := d'
      have hDD : D = D' := funext fun x => funext fun y => hd x y
      subst hDD
      rfl
    · rintro ⟨R, h1, h2, h3⟩
      classical
      have : Fintype L := Fintype.ofFinite L
      have mono : ∀ a b : L, a ≤ b → ∀ x y, R a x y → R b x y := by
        intro a b hab x y h
        rw [← inf_eq_left.mpr hab, h1] at h
        exact (Setoid.inf_iff_and.mp h).2
      have fin : ∀ x y (T : Finset L), (∀ a ∈ T, R a x y) → R (T.inf id) x y := by
        intro x y T
        induction T using Finset.induction_on with
        | empty =>
          intro _
          rw [Finset.inf_empty, h3]
          trivial
        | insert a T _ ih =>
          intro h
          rw [Finset.inf_insert, h1]
          exact Setoid.inf_iff_and.mpr ⟨h a (Finset.mem_insert_self a T),
            ih fun b hb => h b (Finset.mem_insert_of_mem hb)⟩
      obtain ⟨D, hD⟩ : ∃ D : X → X → L, ∀ x y a, D x y ≤ a ↔ R a x y :=
        ⟨fun x y => (Finset.univ.filter (fun a => R a x y)).inf id, fun x y a =>
          ⟨fun h => mono _ _ h x y (fin x y _ fun b hb => (Finset.mem_filter.mp hb).2),
           fun h => Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)⟩⟩
      have hbot : ∀ x y, R ⊥ x y ↔ x = y := fun x y =>
        iff_of_eq (congrArg (fun s : Setoid X => s x y) h2)
      refine ⟨⟨D, fun x y => ?_, fun x y => ?_, fun x y z => ?_⟩, ?_⟩
      · rw [← le_bot_iff, hD, hbot]
      · exact le_antisymm
          ((hD x y (D y x)).mpr ((R (D y x)).symm' ((hD y x (D y x)).mp le_rfl)))
          ((hD y x (D x y)).mpr ((R (D x y)).symm' ((hD x y (D x y)).mp le_rfl)))
      · exact (hD x z (D x y ⊔ D y z)).mpr ((R (D x y ⊔ D y z)).trans'
          ((hD x y _).mp le_sup_left) ((hD y z _).mp le_sup_right))
      · beta_reduce
        congr 1
        funext a
        exact Setoid.ext fun x y => hD x y a
  refine ⟨fun X => Equiv.ofBijective _ (key X).choose_spec.1,
    fun X d a x y => (key X).choose_spec.2 d a x y, ?_⟩
  intro X Y d d' S f
  have hX := (key X).choose_spec.2 d
  have hY := (key Y).choose_spec.2 d'
  have hiff : (∀ (a : L) (x y : S),
      ((Equiv.ofBijective _ (key X).choose_spec.1) d).rel a x y ↔
        ((Equiv.ofBijective _ (key Y).choose_spec.1) d').rel a (f x) (f y)) ↔
      ∀ (a : L) (x y : S), d.dist x y ≤ a ↔ d'.dist (f x) (f y) ≤ a :=
    forall_congr' fun a => forall_congr' fun x => forall_congr' fun y =>
      iff_congr (hX a x y) (hY a (f x) (f y))
  refine Iff.trans ?_ (and_congr_right fun _ => hiff.symm)
  constructor
  · intro h
    refine ⟨fun x y hxy => ?_, fun a x y => by rw [h x y]⟩
    apply Subtype.ext
    rw [← d.zero_iff, ← h x y, hxy]
    exact (d'.zero_iff _ _).2 rfl
  · rintro ⟨-, h⟩ x y
    exact le_antisymm ((h _ x y).mp le_rfl) ((h _ x y).mpr le_rfl)
