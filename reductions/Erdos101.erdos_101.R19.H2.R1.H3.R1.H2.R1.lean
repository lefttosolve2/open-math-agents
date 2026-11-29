import OMAReductions.R_Erdos101_erdos_101_R19_H2_R1_H3_R1

namespace OMA.R_Erdos101_erdos_101_R19_H2_R1_H3_R1_H2_R1

open Finset
open scoped Classical

/-- Triangle removal applied to three copies of the point set. The indexed triples
give edge-disjoint triangles. Discarding the indexed triangles leaves cubically
many triangles assembled from distinct indices. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (α β : Type) (P : Finset α) (F : Finset β) (u v w : β → α),
    N ≤ P.card → ε * (P.card : ℝ)^2 ≤ F.card →
    (∀ f ∈ F, u f ∈ P ∧ v f ∈ P ∧ w f ∈ P) →
    (∀ f ∈ F, ∀ g ∈ F, f ≠ g →
      ¬ (u f = u g ∧ v f = v g) ∧ ¬ (v f = v g ∧ w f = w g) ∧
      ¬ (w f = w g ∧ u f = u g)) →
    ∃ T : Finset (α × α × α), δ * (P.card : ℝ)^3 ≤ T.card ∧
      ∀ t ∈ T, ∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
        u a = t.1 ∧ v a = t.2.1 ∧ v b = t.2.1 ∧ w b = t.2.2 ∧
        w c = t.2.2 ∧ u c = t.1

/-- Count ordered triangles with three distinct transversal sides.
The vertices belong to the first three reconstructed classes. -/
def H2 : Prop :=
  let onGraph (f p : ℝ × ℝ) := p.2 = f.1 * p.1 + f.2
  let hits (P : Finset (ℝ × ℝ)) (f : ℝ × ℝ) := P.filter (onGraph f)
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ (P : Finset (ℝ × ℝ))
    (W A : Fin 4 → Finset (ℝ × ℝ)),
    let column (x : ℝ) := (P.filter fun p => p.1 = x).card
    let row (y : ℝ) := (P.filter fun p => p.2 = y).card
    N ≤ P.card → ((∀ x, column x ≤ 3) ∧ (∀ y, row y ≤ 3) ∧ ∀ f, (hits P f).card ≤ 4) →
    (univ.biUnion W) ⊆ P → (univ.biUnion W).card ^ 3 ≤ P.card ^ 2 →
    (∀ i j, i ≠ j → Disjoint (W i) (W j) ∧ Disjoint (A i) (A j)) →
    (∀ i, A i ⊆ P) →
    (∀ i : Fin 4, i.val < 2 → ∀ p ∈ A i, column p.1 = 3 ∧ row p.2 = 3) →
    (∀ i, ∀ p ∈ A i, ∃ g h : ℝ × ℝ,
      (hits P g).card = 4 ∧ (hits P h).card = 4 ∧ g ≠ h ∧ onGraph g p ∧ onGraph h p ∧
      2 ≤ (hits ((W i).erase p) g).card ∧ 2 ≤ (hits ((W i).erase p) h).card) →
    ∀ T : Finset ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)),
    (∀ t ∈ T, t.1 ∈ A 0 ∧ t.2.1 ∈ A 1 ∧ t.2.2 ∈ A 2 ∧
      ∃ a b c, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      onGraph a t.1 ∧ onGraph a t.2.1 ∧ onGraph b t.2.1 ∧ onGraph b t.2.2 ∧
      onGraph c t.2.2 ∧ onGraph c t.1 ∧
      ∀ f ∈ [a,b,c], ∀ i, ∃ p ∈ A i, onGraph f p) →
    (T.card : ℝ) < δ * (P.card : ℝ)^3

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R19_H2_R1_H3_R1.H2 := by
  classical
  intro many few ε he
  obtain ⟨δ, hd, N, hN⟩ := many ε he
  obtain ⟨L, hL⟩ := few δ hd
  refine ⟨max N L, ?_⟩
  intro P F W A column row hn cap sub size dis inside full recov transv
  by_contra! dense
  let x (f : ℝ × ℝ) (i : Fin 4) :=
    if h : f ∈ F then (transv f h i).choose else (0,0)
  have spec {f} (hf : f ∈ F) (i : Fin 4) :
      x f i ∈ A i ∧ (x f i).2 = f.1 * (x f i).1 + f.2 := by
    simpa only [x, dif_pos hf] using (transv f hf i).choose_spec
  have unique {f g} (hf : f ∈ F) (hg : g ∈ F) (hne : f ≠ g)
      {i j : Fin 4} (hij : i ≠ j) : ¬ (x f i = x g i ∧ x f j = x g j) := by
    rintro ⟨hi,hj⟩
    have eq := OMA.R_Erdos101_erdos_101_R19_H2_R1_H3_R1.slope_intersection hne
      (spec hf i).2 (hi ▸ (spec hg i).2) (spec hf j).2 (hj ▸ (spec hg j).2)
    exact disjoint_left.mp (dis i j hij).2 (spec hf i).1 (eq ▸ (spec hf j).1)
  obtain ⟨T, large, cert⟩ := hN _ _ P F (fun f => x f 0) (fun f => x f 1)
    (fun f => x f 2) ((le_max_left ..).trans hn) dense
    (fun f hf => ⟨inside _ (spec hf 0).1, inside _ (spec hf 1).1, inside _ (spec hf 2).1⟩)
    (fun f hf g hg ne => ⟨unique hf hg ne (by decide), unique hf hg ne (by decide),
      unique hf hg ne (by decide)⟩)
  apply (not_lt_of_ge large)
  apply hL P W A ((le_max_right ..).trans hn) cap sub size dis inside full recov T
  intro t ht
  obtain ⟨a,ha,b,hb,c,hc,ab,bc,ca,h₀,h₁,h₂,h₃,h₄,h₅⟩ := cert t ht
  refine ⟨h₀ ▸ (spec ha 0).1, h₁ ▸ (spec ha 1).1, h₃ ▸ (spec hb 2).1,
    a,b,c,ab,bc,ca,h₀ ▸ (spec ha 0).2,h₁ ▸ (spec ha 1).2,h₂ ▸ (spec hb 1).2,
    h₃ ▸ (spec hb 2).2,h₄ ▸ (spec hc 2).2,h₅ ▸ (spec hc 0).2,?_⟩
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact transv _ ha
  · exact transv _ hb
  · exact transv _ hc

end OMA.R_Erdos101_erdos_101_R19_H2_R1_H3_R1_H2_R1
