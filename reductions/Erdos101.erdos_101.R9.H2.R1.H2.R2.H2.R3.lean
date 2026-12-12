import OMAReductions.R_Erdos101_erdos_101_R9_H2_R1_H2_R2

/-! Extract off-base triangles from a dense family of anchored four-point lines. -/
namespace OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R2_H2_R3

open scoped Classical

/-- Triangle removal for a linear system of ordered triples, with a bounded
exceptional set in each fiber over a base pair. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (A E : Type) [Fintype A] [Fintype E] (x y z : E → A)
      (bad : E → Finset A),
      N ≤ Fintype.card A → η * (Fintype.card A : ℝ) ^ 2 ≤ Fintype.card E →
      Function.Injective (fun e => (x e, y e)) →
      Function.Injective (fun e => (x e, z e)) →
      Function.Injective (fun e => (y e, z e)) →
      (∀ e, (bad e).card ≤ 4) →
      ∃ G : Finset (A × E), δ * (Fintype.card A : ℝ) ^ 3 ≤ G.card ∧
        ∀ p ∈ G, p.1 ∉ bad p.2 ∧
          (∃ f, x f = p.1 ∧ y f = y p.2) ∧ (∃ g, x g = p.1 ∧ z g = z p.2)

/-- Count ordered triangles with four-point sides, two vertices visible
from the anchors, and the third vertex off the base. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ V : Finset (Fin 3 → ℝ),
    let inc := fun (w v : Fin 3 → ℝ) => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0
    let four := fun w => w ≠ 0 ∧ (V.filter (inc w)).card = 4
    let joined := fun u v => ∃ w, four w ∧ inc w u ∧ inc w v
    N ≤ V.card → (∀ v ∈ V, v ≠ 0) →
    (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
    (∀ w, w ≠ 0 → (V.filter (inc w)).card ≤ 4) →
    ∀ S ⊆ V, S.card = 5 → ∀ T : Finset (V × V × V),
      (∀ p ∈ T, ∃ w, four w ∧ ¬ inc w p.1 ∧ inc w p.2.1 ∧ inc w p.2.2 ∧
        p.2.1 ≠ p.2.2 ∧ joined p.1 p.2.1 ∧ joined p.1 p.2.2 ∧
        ∀ a ∈ S, ∀ v ∈ ({p.2.1.val, p.2.2.val} : Finset (Fin 3 → ℝ)),
          a ≠ v ∧ joined a v) →
      (T.card : ℝ) < δ * (V.card : ℝ) ^ 3

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R2.H2 := by
  classical
  intro remove sparse η hη
  obtain ⟨δ, hδ, M, extract⟩ := remove η hη
  obtain ⟨N, bound⟩ := sparse δ hδ
  refine ⟨max M N, ?_⟩
  intro V
  dsimp only
  intro hsize hn hi hc S hS hfive L hu hl
  by_contra! large
  choose hf b hb c hcv hbc honb honc ha using fun e : L => hl e e.property
  let y (e : L) : V := ⟨b e, hb e⟩
  let z (e : L) : V := ⟨c e, hcv e⟩
  let inc := fun (w v : Fin 3 → ℝ) => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0
  have third (e : L) : ∃ a : V, inc e a ∧ a.val ≠ b e ∧ a.val ≠ c e := by
    by_contra! h
    have sub : V.filter (inc e) ⊆ {b e, c e} := by
      intro v hv
      obtain ⟨hvV, hon⟩ := Finset.mem_filter.mp hv
      by_cases eq : v = b e
      · simp [eq]
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (h ⟨v, hvV⟩ hon eq)))
    have small := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    rw [(show (V.filter (inc e)).card = 4 from (hf e).2)] at small
    simp at small
  choose x hx hxy hxz using third
  have unique (s t : L → V) (hs : ∀ e : L, inc e (s e)) (ht : ∀ e : L, inc e (t e))
      (hst : ∀ e, (s e).val ≠ (t e).val) :
      Function.Injective (fun e => (s e, t e)) := by
    intro e f he
    by_contra h
    have es := congrArg Prod.fst he
    have et := congrArg Prod.snd he
    change s e = s f at es
    change t e = t f at et
    obtain ⟨r, hr⟩ := OMA.R_Erdos101_erdos_101_R9_H2_R1.central_plane_unique_of_indep_pair
      (hn _ (t e).property) (hi _ (s e).property _ (t e).property (hst e))
      (hf f).1 (hs e) (ht e) (es ▸ hs f) (et ▸ ht f)
    exact hu e e.property f f.property (fun eq => h (Subtype.ext eq)) r hr
  let bad (e : L) := Finset.univ.filter fun a : V => inc e a
  have badcard (e : L) : (bad e).card ≤ 4 := by
    rw [← (show (V.filter (inc e)).card = 4 from (hf e).2)]
    apply Finset.card_le_card_of_injOn Subtype.val
    · intro a ha
      exact Finset.mem_filter.mpr ⟨a.property, (Finset.mem_filter.mp ha).2⟩
    · exact Subtype.val_injective.injOn
  have yz := unique y z honb honc hbc
  obtain ⟨G, big, hG⟩ := extract V L x y z bad (by simpa using (le_max_left M N).trans hsize)
    (by simpa using large) (unique x y hx honb hxy) (unique x z hx honc hxz) yz badcard
  let pack (p : V × L) := (p.1, y p.2, z p.2)
  have inj : Function.Injective pack := by
    intro p q eq
    have hp := congrArg Prod.fst eq
    have he := congrArg Prod.snd eq
    exact Prod.ext hp (yz he)
  have small := bound V ((le_max_right M N).trans hsize) hn hi hc S hS hfive (G.image pack) (by
    intro t ht
    obtain ⟨⟨a,e⟩, hp, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨off, ⟨f, hfa, hfy⟩, ⟨g, hga, hgz⟩⟩ := hG _ hp
    change x f = a at hfa
    change x g = a at hga
    change y f = y e at hfy
    change z g = z e at hgz
    dsimp only [pack, Prod.fst, Prod.snd]
    exact ⟨e, hf e, fun h => off (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩),
      honb e, honc e, fun eq => hbc e (congrArg Subtype.val eq),
      ⟨f, hf f, hfa ▸ hx f, hfy ▸ (show inc f (y f) from honb f)⟩,
      ⟨g, hf g, hga ▸ hx g, hgz ▸ (show inc g (z g) from honc g)⟩, ha e⟩)
  rw [Finset.card_image_of_injective _ inj] at small
  exact small.not_ge (by simpa using big)

end OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R2_H2_R3
