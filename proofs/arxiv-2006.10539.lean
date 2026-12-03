import OMAStatements.S_arxiv_2006_10539

namespace OMA.X_arxiv_2006_10539
open OMA.S_arxiv_2006_10539

theorem subst_truth {W α κ : Type*} (R : W → W → Prop) (M : κ → W → Prop)
    (σ : α → Formula κ) : ∀ (A : Formula α) (w : W),
    (A.subst σ).truth R M w ↔ A.truth R (fun p v => (σ p).truth R M v) w := by
  intro A
  induction A with
  | atom p => intro w; exact Iff.rfl
  | bot => intro w; exact Iff.rfl
  | imp A B ihA ihB => intro w; simp only [Formula.subst, Formula.truth, ihA, ihB]
  | box A ih => intro w; simp only [Formula.subst, Formula.truth, ih]

theorem local_truth {W α : Type*} (R : W → W → Prop) (V V' : α → W → Prop) (S : Set W)
    (hS : ∀ x ∈ S, ∀ y, R x y → y ∈ S) (hV : ∀ p, ∀ x ∈ S, (V' p x ↔ V p x)) :
    ∀ (A : Formula α), ∀ x ∈ S, (A.truth R V' x ↔ A.truth R V x) := by
  intro A
  induction A with
  | atom p => intro x hx; exact hV p x hx
  | bot => intro x _; exact Iff.rfl
  | imp A B ihA ihB =>
    intro x hx; simp only [Formula.truth]; rw [ihA x hx, ihB x hx]
  | box A ih =>
    intro x hx; simp only [Formula.truth]
    exact forall_congr' fun v => imp_congr_right fun hr => ih v (hS x hx v hr)

def disj {κ : Type*} : List (Formula κ) → Formula κ
  | [] => .bot
  | D :: l => .imp (.imp D .bot) (disj l)

theorem disj_truth {W κ : Type*} (R : W → W → Prop) (M : κ → W → Prop) :
    ∀ (l : List (Formula κ)) (w : W), (disj l).truth R M w ↔ ∃ D ∈ l, D.truth R M w := by
  intro l
  induction l with
  | nil => intro w; simp [disj, Formula.truth]
  | cons D l ih =>
    intro w
    simp only [disj, Formula.truth, ih, List.mem_cons]
    by_cases hD : D.truth R M w
    · constructor
      · intro _; exact ⟨D, Or.inl rfl, hD⟩
      · intro _ h; exact absurd hD h
    · constructor
      · intro h; obtain ⟨E, hE, hEw⟩ := h hD; exact ⟨E, Or.inr hE, hEw⟩
      · rintro ⟨E, hE | hE, hEw⟩ _
        · subst hE; exact absurd hEw hD
        · exact ⟨E, hE, hEw⟩

end OMA.X_arxiv_2006_10539

open OMA.S_arxiv_2006_10539 OMA.X_arxiv_2006_10539 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_10539.main := by
  intro W α κ R trans M T agree fin definable
  classical
  ext A
  constructor
  · intro hA V w
    choose D hD using definable
    set S : Set W := insert w {v | R w v} with hSdef
    have hSfin : S.Finite := (fin w).insert w
    have hS : ∀ x ∈ S, ∀ y, R x y → y ∈ S := by
      intro x hx y hxy
      rcases hx with rfl | hx
      · exact Or.inr hxy
      · exact Or.inr (trans hx hxy)
    let σ : α → Formula κ := fun p =>
      disj ((hSfin.toFinset.toList.filter (fun y => V p y)).map D)
    have hagree : ∀ p, ∀ x ∈ S, ((σ p).truth R M x ↔ V p x) := by
      intro p x hx
      simp only [σ, disj_truth, List.mem_map, List.mem_filter, Finset.mem_toList,
        Set.Finite.mem_toFinset, decide_eq_true_eq]
      constructor
      · rintro ⟨E, ⟨y, ⟨_, hVy⟩, rfl⟩, hEx⟩
        rw [hD] at hEx; subst hEx; exact hVy
      · intro hVx; exact ⟨D x, ⟨x, ⟨hx, hVx⟩, rfl⟩, (hD x x).mpr rfl⟩
    have h1 := (agree _).mp (hA σ) w
    rw [subst_truth] at h1
    exact (local_truth R V _ S hS hagree A w (Set.mem_insert w _)).mp h1
  · intro hA σ
    rw [agree]
    intro w
    rw [subst_truth]
    exact hA _ w
