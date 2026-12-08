import OMAStatements.S_mo_133067
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finsupp.Basic

namespace OMA.S_mo_133067

private theorem entry_mem_weight {outer inner weight : YoungDiagram}
    (T : Tableau outer inner weight.rowLen) (a : SkewCells outer inner) :
    (T.val a, 0) ∈ weight := by
  have h : 0 < countLabel Finset.univ T.val (T.val a) := Finset.card_pos.mpr ⟨a, by simp⟩
  exact YoungDiagram.mem_iff_lt_rowLen.mpr (T.property.2 (T.val a) ▸ h)

private theorem finiteLR (outer inner weight : YoungDiagram) :
    Finite (LRTableau outer inner weight) := by
  let encode (T : LRTableau outer inner weight) (a : SkewCells outer inner) :
      Fin (weight.colLen 0) :=
    ⟨T.val.val a, YoungDiagram.mem_iff_lt_colLen.mp (entry_mem_weight T.val a)⟩
  apply Finite.of_injective encode
  intro T U h
  exact Subtype.ext (Subtype.ext (funext fun a => congrArg (fun f => (f a).val) h))

private def triangle (n : ℕ) : YoungDiagram where
  cells := (Finset.range n ×ˢ Finset.range n).filter fun c => c.1 + c.2 < n
  isLowerSet := by
    intro b a hab hb
    have hsum : b.1 + b.2 < n := (Finset.mem_filter.mp hb).2
    have hr : a.1 ≤ b.1 := hab.1
    have hc : a.2 ≤ b.2 := hab.2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩, by omega⟩

private theorem mem_triangle {n : ℕ} {c : ℕ × ℕ} :
    c ∈ triangle n ↔ c.1 + c.2 < n := by
  change c ∈ (Finset.range n ×ˢ Finset.range n).filter (fun a => a.1 + a.2 < n) ↔ _
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

private theorem triangle_le (n : ℕ) : triangle n ≤ triangle (n + 1) := by
  intro c hc
  exact mem_triangle.mpr (Nat.lt_succ_of_lt (mem_triangle.mp hc))

private theorem mem_diagonal {n : ℕ} {c : ℕ × ℕ} :
    c ∈ (triangle (n + 1)).cells \ (triangle n).cells ↔ c.1 + c.2 = n := by
  simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, mem_triangle]
  omega

private def diagonalRows (n : ℕ) :
    SkewCells (triangle (n + 1)) (triangle n) ≃ Fin (n + 1) where
  toFun a := ⟨a.val.1, by have := mem_diagonal.mp a.property; omega⟩
  invFun i := ⟨(i.val, n - i.val), mem_diagonal.mpr (by have := i.isLt; dsimp; omega)⟩
  left_inv a := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have := mem_diagonal.mp a.property
      change n - a.val.1 = a.val.2
      omega
  right_inv i := rfl

private theorem diagonalSemistandard (n : ℕ) (entry : SkewCells (triangle (n + 1))
    (triangle n) → ℕ) : Semistandard entry := by
  constructor
  · intro a b hrow hcol
    have ha := mem_diagonal.mp a.property
    have hb := mem_diagonal.mp b.property
    omega
  · intro a b hcol hrow
    have ha := mem_diagonal.mp a.property
    have hb := mem_diagonal.mp b.property
    omega

private noncomputable def wt (n : ℕ) : ℕ →₀ ℕ := Finsupp.single 0 n + Finsupp.single 1 1

private theorem wt_zero (n : ℕ) : wt n 0 = n := by simp [wt]

private theorem wt_one (n : ℕ) : wt n 1 = 1 := by simp [wt]

private theorem wt_eq_zero {n i : ℕ} (h0 : i ≠ 0) (h1 : i ≠ 1) : wt n i = 0 := by
  simp [wt, h0, h1]

private def tableauAt (n : ℕ) (e : SkewCells (triangle (n + 1)) (triangle n)) :
    Tableau (triangle (n + 1)) (triangle n) (wt n) := by
  let entry (x : SkewCells (triangle (n + 1)) (triangle n)) := if x = e then 1 else 0
  refine ⟨entry, diagonalSemistandard n entry, ?_⟩
  have hcard : Fintype.card (SkewCells (triangle (n + 1)) (triangle n)) = n + 1 :=
    (Fintype.card_congr (diagonalRows n)).trans (Fintype.card_fin (n + 1))
  have hone : (Finset.univ.filter fun x => entry x = 1) = {e} := by
    ext x
    by_cases h : x = e <;> simp [entry, h]
  intro i
  rcases i with _ | _ | k
  · rw [wt_zero, countLabel]
    have hz : (Finset.univ.filter fun x => entry x = 0) = Finset.univ.erase e := by
      ext x
      by_cases h : x = e <;> simp [entry, h]
    rw [hz, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
    omega
  · rw [wt_one, countLabel, hone]
    simp
  · rw [wt_eq_zero (by omega) (by omega), countLabel]
    have hz : (Finset.univ.filter fun x => entry x = k + 2) = ∅ := by
      ext x
      by_cases h : x = e <;> simp [entry, h]
    rw [hz]
    simp

private theorem tableauAt_bijective (n : ℕ) : Function.Bijective (tableauAt n) := by
  classical
  constructor
  · intro a b hab
    by_contra hne
    have h := congrArg (fun T : Tableau _ _ _ => T.val a) hab
    simp [tableauAt, hne] at h
  · intro T
    have hone : countLabel Finset.univ T.val 1 = 1 := by simpa [wt_one] using T.property.2 1
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hone
    refine ⟨a, Subtype.ext (funext fun x => ?_)⟩
    have hentry : T.val x = 1 ↔ x = a := by
      have hx := Finset.ext_iff.mp ha x
      simpa using hx
    have hpos : 0 < countLabel Finset.univ T.val (T.val x) :=
      Finset.card_pos.mpr ⟨x, by simp⟩
    have hlt : T.val x < 2 := by
      by_contra hge
      push Not at hge
      have hz : wt n (T.val x) = 0 := wt_eq_zero (by omega) (by omega)
      rw [T.property.2 (T.val x), hz] at hpos
      omega
    change (if x = a then 1 else 0) = T.val x
    by_cases h : x = a
    · rw [if_pos h]
      exact (hentry.mpr h).symm
    · rw [if_neg h]
      have hne : T.val x ≠ 1 := fun he => h (hentry.mp he)
      omega

private theorem emptyTarget :
    Nonempty (Fin 0 ≃ Tableau (⊥ : YoungDiagram) ⊥ (wt 0)) := by
  have hempty : IsEmpty (SkewCells (⊥ : YoungDiagram) ⊥) :=
    ⟨fun a => by have := a.property; simp at this⟩
  have : IsEmpty (Tableau (⊥ : YoungDiagram) ⊥ (wt 0)) := ⟨by
    intro T
    have h := T.property.2 1
    have hz : countLabel Finset.univ T.val 1 = 0 := by
      rw [countLabel, Finset.card_eq_zero]
      exact Finset.eq_empty_iff_forall_notMem.mpr fun x _ => hempty.false x
    rw [wt_one] at h
    omega⟩
  exact ⟨Equiv.equivOfIsEmpty _ _⟩

private theorem realize (k : ℕ) :
    ∃ (outer inner : YoungDiagram) (weight : ℕ →₀ ℕ), inner ≤ outer ∧
      Nonempty (Fin k ≃ Tableau outer inner weight) := by
  cases k with
  | zero => exact ⟨⊥, ⊥, wt 0, bot_le, emptyTarget⟩
  | succ n =>
    exact ⟨triangle (n + 1), triangle n, wt n, triangle_le n,
      ⟨(diagonalRows n).symm.trans (Equiv.ofBijective _ (tableauAt_bijective n))⟩⟩

end OMA.S_mo_133067

open OMA.S_mo_133067

theorem OMA.solution : type_of% @OMA.S_mo_133067.main := by
  intro tau sigma rho _
  let : Finite (LRTableau tau sigma rho) := finiteLR tau sigma rho
  let : Fintype (LRTableau tau sigma rho) := Fintype.ofFinite (LRTableau tau sigma rho)
  obtain ⟨outer, inner, weight, hshape, ⟨e⟩⟩ := realize (Fintype.card (LRTableau tau sigma rho))
  exact ⟨outer, inner, weight, hshape, ⟨(Fintype.equivFin _).trans e⟩⟩
