import OMAStatements.S_arxiv_2006_10539

open OMA.S_arxiv_2006_10539

private def fOr {κ : Type*} (A B : Formula κ) : Formula κ :=
  .imp (.imp A .bot) B

private def bigDisj {κ : Type*} : List (Formula κ) → Formula κ
  | [] => .bot
  | A :: As => fOr A (bigDisj As)

private lemma truth_fOr {W κ : Type*} (R : W → W → Prop) (M : κ → W → Prop)
    (A B : Formula κ) (w : W) :
    (fOr A B).truth R M w ↔ A.truth R M w ∨ B.truth R M w := by
  simp only [fOr, Formula.truth]
  tauto

private lemma truth_bigDisj {W κ : Type*} (R : W → W → Prop) (M : κ → W → Prop)
    (L : List (Formula κ)) (w : W) :
    (bigDisj L).truth R M w ↔ ∃ D ∈ L, D.truth R M w := by
  induction L with
  | nil => simp [bigDisj, Formula.truth]
  | cons A As ih =>
    simp only [bigDisj, truth_fOr, ih, List.mem_cons, exists_eq_or_imp]

private lemma truth_subst_eq {W α κ : Type*} (R : W → W → Prop)
    (M : κ → W → Prop) (σ : α → Formula κ) (V : α → W → Prop)
    (S : Set W) (hS : ∀ u ∈ S, ∀ v, R u v → v ∈ S)
    (hagree : ∀ p, ∀ u ∈ S, (σ p).truth R M u ↔ V p u) :
    ∀ (A : Formula α) (u : W), u ∈ S →
      ((A.subst σ).truth R M u ↔ A.truth R V u)
  | .atom p, u, hu => hagree p u hu
  | .bot, _, _ => Iff.rfl
  | .imp A B, u, hu => by
      simp only [Formula.subst, Formula.truth]
      rw [truth_subst_eq R M σ V S hS hagree A u hu,
          truth_subst_eq R M σ V S hS hagree B u hu]
  | .box A, u, hu => by
      simp only [Formula.subst, Formula.truth]
      exact ⟨fun h v huv => (truth_subst_eq R M σ V S hS hagree A v (hS u hu v huv)).mp (h v huv),
             fun h v huv => (truth_subst_eq R M σ V S hS hagree A v (hS u hu v huv)).mpr (h v huv)⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_10539.main := by
  intro W α κ R trans M T agree finiteSuccessors definable
  ext A
  simp only [restrictedLogic, frameLogic, Set.mem_setOf_eq, agree]
  constructor
  · intro hA V w₀
    let S : Set W := insert w₀ {v | R w₀ v}
    have hS_fin : S.Finite := (finiteSuccessors w₀).insert w₀
    have hS_closed : ∀ u ∈ S, ∀ v, R u v → v ∈ S := by
      intro u hu v huv
      rcases hu with rfl | hwu
      · exact Or.inr huv
      · exact Or.inr (trans hwu huv)
    choose D hD using definable
    classical
    let σ : α → Formula κ := fun p =>
      let Sp : Set W := {u ∈ S | V p u}
      have hSp_fin : Sp.Finite := hS_fin.subset (fun _ hu => hu.1)
      bigDisj (hSp_fin.toFinset.toList.map D)
    have hagree : ∀ p, ∀ u ∈ S, (σ p).truth R M u ↔ V p u := by
      intro p u hu
      simp only [σ, truth_bigDisj, List.mem_map, Finset.mem_toList, Set.Finite.mem_toFinset,
        Set.mem_setOf_eq]
      constructor
      · rintro ⟨_, ⟨v, ⟨_, hVp⟩, rfl⟩, hDu⟩
        have huv : u = v := (hD v u).mp hDu
        rw [huv]
        exact hVp
      · intro hVp
        exact ⟨D u, ⟨u, ⟨hu, hVp⟩, rfl⟩, (hD u u).mpr rfl⟩
    have heq := truth_subst_eq R M σ V S hS_closed hagree A w₀ (Or.inl rfl)
    exact heq.mp (hA σ w₀)
  · intro hA σ w
    let V : α → W → Prop := fun p u => (σ p).truth R M u
    have heq := truth_subst_eq R M σ V Set.univ (fun _ _ _ _ => trivial)
      (fun _ _ _ => Iff.rfl) A w trivial
    exact heq.mpr (hA V w)
