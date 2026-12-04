import OMAStatements.S_arxiv_2006_10539

-- Proof of arXiv:2006.10539 Theorem 2.1 (NO_RIVAL_ARXIV_LEFT PR 140910, faithful).

namespace Arxiv200610539Proof

open OMA.S_arxiv_2006_10539

lemma truth_subst {W α κ : Type*} (R : W → W → Prop) (M : κ → W → Prop)
    (σ : α → Formula κ) (A : Formula α) :
    ∀ w : W, (A.subst σ).truth R M w ↔ A.truth R (fun p v => (σ p).truth R M v) w := by
  induction A with
  | atom p => intro w; rfl
  | bot => intro w; rfl
  | imp A B ihA ihB =>
    intro w
    simp only [Formula.subst, Formula.truth, ihA w, ihB w]
  | box A ihA =>
    intro w
    simp only [Formula.subst, Formula.truth]
    exact forall₂_congr fun v _ => ihA v

def disj {κ : Type*} : List (Formula κ) → Formula κ
  | [] => .bot
  | F :: Fs => .imp (.imp F .bot) (disj Fs)

lemma truth_disj {W κ : Type*} (R : W → W → Prop) (M : κ → W → Prop)
    (L : List (Formula κ)) (w : W) :
    (disj L).truth R M w ↔ ∃ F ∈ L, F.truth R M w := by
  induction L with
  | nil => simp [disj, Formula.truth]
  | cons F Fs ih =>
    simp only [disj, Formula.truth, ih, List.mem_cons]
    constructor
    · intro h
      by_cases hF : F.truth R M w
      · exact ⟨F, Or.inl rfl, hF⟩
      · obtain ⟨G, hG, hGt⟩ := h hF
        exact ⟨G, Or.inr hG, hGt⟩
    · rintro ⟨G, rfl | hG, hGt⟩ hF
      · exact absurd hGt hF
      · exact ⟨G, hG, hGt⟩

lemma truth_congr_on_upward {W α : Type*} (R : W → W → Prop)
    (V₁ V₂ : α → W → Prop) (S : Set W) (hup : ∀ ⦃x y⦄, x ∈ S → R x y → y ∈ S)
    (hV : ∀ p, ∀ v ∈ S, V₁ p v ↔ V₂ p v) (A : Formula α) :
    ∀ v ∈ S, A.truth R V₁ v ↔ A.truth R V₂ v := by
  induction A with
  | atom p => intro v hv; exact hV p v hv
  | bot => intro _ _; rfl
  | imp A B ihA ihB =>
    intro v hv
    simp only [Formula.truth, ihA v hv, ihB v hv]
  | box A ihA =>
    intro v hv
    simp only [Formula.truth]
    exact forall₂_congr fun u hvu => ihA u (hup hv hvu)

lemma main_proof : ∀ {W α κ : Type*} (R : W → W → Prop)
    (trans : ∀ ⦃x y z⦄, R x y → R y z → R x z)
    (M : κ → W → Prop) (T : Formula κ → Prop)
    (agree : ∀ B, T B ↔ ∀ w, B.truth R M w)
    (finiteSuccessors : ∀ w, {v | R w v}.Finite)
    (definable : ∀ x, ∃ D : Formula κ, ∀ w, D.truth R M w ↔ w = x),
    (restrictedLogic T : Set (Formula α)) = frameLogic R := by
  classical
  intro W α κ R trans M T agree finiteSuccessors definable
  ext A
  constructor
  · intro hA V w₀
    choose D hD using definable
    let S : Set W := insert w₀ {v | R w₀ v}
    have hS_fin : S.Finite := (finiteSuccessors w₀).insert w₀
    have hup : ∀ ⦃x y⦄, x ∈ S → R x y → y ∈ S := by
      intro x y hx hxy
      rcases hx with rfl | hx'
      · exact Or.inr hxy
      · exact Or.inr (trans hx' hxy)
    let σ : α → Formula κ := fun p =>
      disj ((hS_fin.toFinset.filter fun x => V p x).toList.map D)
    have hV_agree : ∀ p, ∀ v ∈ S, (σ p).truth R M v ↔ V p v := by
      intro p v hv
      simp only [σ, truth_disj, List.mem_map, Finset.mem_toList, Finset.mem_filter,
        Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨_, ⟨x, ⟨_, hVx⟩, rfl⟩, hvx⟩
        rw [(hD x v).mp hvx]
        exact hVx
      · intro hVv
        exact ⟨D v, ⟨v, ⟨hv, hVv⟩, rfl⟩, (hD v v).mpr rfl⟩
    have hT : T (A.subst σ) := hA σ
    have hM : (A.subst σ).truth R M w₀ := (agree _).mp hT w₀
    have hV1 : A.truth R (fun p v => (σ p).truth R M v) w₀ := (truth_subst R M σ A w₀).mp hM
    exact (truth_congr_on_upward R _ V S hup hV_agree A w₀ (Or.inl rfl)).mp hV1
  · intro hA σ
    refine (agree _).mpr fun w => ?_
    exact (truth_subst R M σ A w).mpr (hA (fun p v => (σ p).truth R M v) w)

end Arxiv200610539Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_10539.main :=
  Arxiv200610539Proof.main_proof
