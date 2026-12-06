import OMAStatements.S_mo_179005
import Mathlib

/-!
# Proof of mo-179005: Direct product preserves non-embeddability into L¹(0,1)

Defines the standard product generating set `P.letters = {(g, 1) | g ∈ A} ∪ {(1, h) | h ∈ B}`
and shows `g ↦ (g, 1)` is an isometric embedding of word metrics: projection onto the first
factor maps any `P.letters`-word for `(x⁻¹ * y, 1)` to an `A.letters`-word of the same length
for `x⁻¹ * y`. Thus any bi-Lipschitz embedding of `G × H` restricts to one of `G`.
-/

namespace OMA.P_mo_179005

open OMA.S_mo_179005

private lemma list_prod_fst {G H : Type*} [Group G] [Group H] (w : List (G × H)) :
    (w.map Prod.fst).prod = w.prod.1 := by
  induction w with
  | nil => simp
  | cons a t ih => simp [ih]

private lemma list_prod_snd {G H : Type*} [Group G] [Group H] (w : List (G × H)) :
    (w.map Prod.snd).prod = w.prod.2 := by
  induction w with
  | nil => simp
  | cons a t ih => simp [ih]

private lemma list_prod_map_inl {G H : Type*} [Group G] [Group H] (w : List G) :
    (w.map (fun g : G => (g, (1 : H)))).prod = (w.prod, 1) := by
  induction w with
  | nil => rfl
  | cons a t ih => simp [ih]

private lemma list_prod_map_inr {G H : Type*} [Group G] [Group H] (w : List H) :
    (w.map (fun h : H => ((1 : G), h))).prod = (1, w.prod) := by
  induction w with
  | nil => rfl
  | cons a t ih => simp [ih]

theorem main_proof :
    ∀ (G H : Type*) [Group G] [Group H] (A : Alphabet G) (B : Alphabet H),
      ¬ Embeds A.letters →
      ∃ P : Alphabet (G × H),
        P.letters = (fun g : G => (g, (1 : H))) '' A.letters ∪
          (fun h : H => ((1 : G), h)) '' B.letters ∧ ¬ Embeds P.letters := by
  intro G H _ _ A B hnot
  let L : Set (G × H) :=
    (fun g : G => (g, (1 : H))) '' A.letters ∪ (fun h : H => ((1 : G), h)) '' B.letters
  let P : Alphabet (G × H) :=
    { letters := L
      finite := (A.finite.image _).union (B.finite.image _)
      unit := Or.inl ⟨1, A.unit, rfl⟩
      inverse := by
        intro x hx
        rcases hx with ⟨g, hg, rfl⟩ | ⟨h, hh, rfl⟩
        · exact Or.inl ⟨g⁻¹, A.inverse g hg, by simp⟩
        · exact Or.inr ⟨h⁻¹, B.inverse h hh, by simp⟩
      generates := by
        intro ⟨g, h⟩
        obtain ⟨wg, hwg, rfl⟩ := A.generates g
        obtain ⟨wh, hwh, rfl⟩ := B.generates h
        refine ⟨wg.map (fun a => (a, (1 : H))) ++ wh.map (fun b => ((1 : G), b)), ?_, ?_⟩
        · intro x hx
          rw [List.mem_append] at hx
          rcases hx with hx | hx
          · rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
            exact Or.inl ⟨a, hwg a ha, rfl⟩
          · rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
            exact Or.inr ⟨b, hwh b hb, rfl⟩
        · simp [list_prod_map_inl, list_prod_map_inr] }
  refine ⟨P, rfl, ?_⟩
  rintro ⟨f, C, hC, hf⟩
  have hwd : ∀ x y : G, wd P.letters (x, (1 : H)) (y, (1 : H)) = wd A.letters x y := by
    intro x y
    apply le_antisymm
    · obtain ⟨w, hw, hprod⟩ := A.generates (x⁻¹ * y)
      have hne : {n | ∃ w : List G, (∀ a ∈ w, a ∈ A.letters) ∧ w.prod = x⁻¹ * y ∧ w.length = n}.Nonempty :=
        ⟨w.length, w, hw, hprod, rfl⟩
      obtain ⟨w₀, hw₀, hprod₀, hlen₀⟩ := Nat.sInf_mem hne
      refine Nat.sInf_le ⟨w₀.map (fun g => (g, (1 : H))), ?_, ?_, ?_⟩
      · intro a ha
        rcases List.mem_map.mp ha with ⟨g, hg, rfl⟩
        exact Or.inl ⟨g, hw₀ g hg, rfl⟩
      · simp [list_prod_map_inl, hprod₀]
      · rw [List.length_map]
        exact hlen₀
    · obtain ⟨w, hw, hprod⟩ := P.generates ((x, (1 : H))⁻¹ * (y, (1 : H)))
      have hne : {n | ∃ w : List (G × H), (∀ a ∈ w, a ∈ P.letters) ∧
          w.prod = (x, (1 : H))⁻¹ * (y, (1 : H)) ∧ w.length = n}.Nonempty :=
        ⟨w.length, w, hw, hprod, rfl⟩
      obtain ⟨w₀, hw₀, hprod₀, hlen₀⟩ := Nat.sInf_mem hne
      refine Nat.sInf_le ⟨w₀.map Prod.fst, ?_, ?_, ?_⟩
      · intro g hg
        rcases List.mem_map.mp hg with ⟨p, hp, rfl⟩
        rcases hw₀ p hp with ⟨g', hg', rfl⟩ | ⟨h', _, rfl⟩
        · exact hg'
        · exact A.unit
      · rw [list_prod_fst, hprod₀]
        simp
      · rw [List.length_map]
        exact hlen₀
  refine hnot ⟨fun g => f (g, (1 : H)), C, hC, fun x y => ?_⟩
  rw [← hwd x y]
  exact hf (x, (1 : H)) (y, (1 : H))

end OMA.P_mo_179005

theorem OMA.solution : type_of% @OMA.S_mo_179005.main := OMA.P_mo_179005.main_proof
