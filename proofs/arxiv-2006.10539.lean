import OMAStatements.S_arxiv_2006_10539
import Mathlib

open OMA.S_arxiv_2006_10539 in
theorem substT {W α κ : Type*} (R : W → W → Prop) (M : κ → W → Prop) (σ : α → Formula κ) :
    ∀ (A : Formula α) (w : W), (A.subst σ).truth R M w ↔ A.truth R (fun p v => (σ p).truth R M v) w := by
  intro A
  induction A with
  | atom p => intro w; exact Iff.rfl
  | bot => intro w; exact Iff.rfl
  | imp A B ihA ihB => intro w; simp only [Formula.subst, Formula.truth, ihA, ihB]
  | box A ih => intro w; simp only [Formula.subst, Formula.truth, ih]

open OMA.S_arxiv_2006_10539 in
theorem genT {W α : Type*} (R : W → W → Prop) (V V' : α → W → Prop) (S : Set W)
    (hS : ∀ x ∈ S, ∀ y, R x y → y ∈ S) (hV : ∀ p, ∀ x ∈ S, (V p x ↔ V' p x)) :
    ∀ (A : Formula α), ∀ w ∈ S, (A.truth R V w ↔ A.truth R V' w) := by
  intro A
  induction A with
  | atom p => intro w hw; exact hV p w hw
  | bot => intro w _; exact Iff.rfl
  | imp A B ihA ihB => intro w hw; simp only [Formula.truth]; rw [ihA w hw, ihB w hw]
  | box A ih =>
    intro w hw; simp only [Formula.truth]
    exact forall_congr' fun v => imp_congr_right fun hr => ih v (hS w hw v hr)

open OMA.S_arxiv_2006_10539 in
theorem foldT {W κ : Type*} (R : W → W → Prop) (M : κ → W → Prop) (D : W → Formula κ)
    (hD : ∀ x w, (D x).truth R M w ↔ w = x) (P : W → Prop) [DecidablePred P] (L : List W) (x : W) :
    (L.foldr (fun v acc => if P v then Formula.imp (Formula.imp (D v) Formula.bot) acc else acc)
      Formula.bot).truth R M x ↔ ∃ v ∈ L, P v ∧ x = v := by
  induction L with
  | nil => simp [Formula.truth]
  | cons v L ih =>
    simp only [List.foldr_cons]
    split_ifs with hv
    · simp only [Formula.truth, ih, hD]
      constructor
      · intro h
        by_cases hx : x = v
        · exact ⟨v, List.mem_cons_self .., hv, hx⟩
        · obtain ⟨u, hu, hpu, rfl⟩ := h hx
          exact ⟨_, List.mem_cons_of_mem _ hu, hpu, rfl⟩
      · rintro ⟨u, hu, hpu, rfl⟩ hne
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact absurd rfl hne
        · exact ⟨_, hu', hpu, rfl⟩
    · rw [ih]
      constructor
      · rintro ⟨u, hu, hpu, rfl⟩
        exact ⟨_, List.mem_cons_of_mem _ hu, hpu, rfl⟩
      · rintro ⟨u, hu, hpu, rfl⟩
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact absurd hpu hv
        · exact ⟨_, hu', hpu, rfl⟩

open OMA.S_arxiv_2006_10539 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_10539.main := by
  intro W α κ R trans M T agree fin definable
  classical
  choose D hD using definable
  ext A
  simp only [restrictedLogic, frameLogic, Set.mem_setOf_eq, agree]
  constructor
  · intro hA V w
    set S : Set W := insert w {v | R w v} with hSdef
    have hSf : S.Finite := (fin w).insert w
    have hS : ∀ x ∈ S, ∀ y, R x y → y ∈ S := by
      rintro x (rfl | hx) y hy
      · exact Or.inr hy
      · exact Or.inr (trans hx hy)
    set L := hSf.toFinset.toList with hL
    let σ : α → Formula κ := fun p => L.foldr
      (fun v acc => if V p v then Formula.imp (Formula.imp (D v) Formula.bot) acc else acc) Formula.bot
    have h1 := (substT R M σ A w).mp (hA σ w)
    refine (genT R _ V S hS ?_ A w (Set.mem_insert _ _)).mp h1
    intro p x hx
    show (σ p).truth R M x ↔ V p x
    rw [foldT R M D hD (V p) L x]
    constructor
    · rintro ⟨v, -, hv, rfl⟩; exact hv
    · intro h
      exact ⟨x, by rw [hL, Finset.mem_toList, Set.Finite.mem_toFinset]; exact hx, h, rfl⟩
  · intro hA σ w
    exact (substT R M σ A w).mpr (hA _ w)
