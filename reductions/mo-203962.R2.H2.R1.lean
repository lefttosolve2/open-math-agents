import OMAReductions.R_mo_203962_R2

-- Credit: @para1lel
-- Two row lengths give three rectangles. Bound each prefix by the capacity
-- of both arms and the top rows or left columns. The first substep realizes
-- this explicit concave bound for every prefix of the same coloring.

namespace FerrersHook

/-- At most two distinct positive row lengths give a union of two rectangles. -/
theorem exists_two_step_shape (D : YoungDiagram)
    (h : ¬ ∃ i j k : ℕ, 0 < D.rowLen k ∧ D.rowLen k < D.rowLen j ∧ D.rowLen j < D.rowLen i) :
    ∃ a b U V : ℕ, ∀ i j : ℕ,
      (i, j) ∈ D ↔ (i < a ∧ j < b + U) ∨ (i < a + V ∧ j < b) := by
  let height := D.colLen 0
  let width := D.rowLen 0
  let last := height - 1
  let b := D.rowLen last
  let a := D.colLen b
  have hbwidth : b ≤ width := D.rowLen_anti 0 last (Nat.zero_le _)
  have haheight : a ≤ height := D.colLen_anti 0 b (Nat.zero_le _)
  have hheight (i : ℕ) : 0 < D.rowLen i ↔ i < height :=
    YoungDiagram.mem_iff_lt_rowLen.symm.trans YoungDiagram.mem_iff_lt_colLen
  have htop (i : ℕ) : b < D.rowLen i ↔ i < a :=
    YoungDiagram.mem_iff_lt_rowLen.symm.trans YoungDiagram.mem_iff_lt_colLen
  have hrow (i : ℕ) : D.rowLen i = 0 ∨ D.rowLen i = b ∨ D.rowLen i = width := by
    by_cases hi : 0 < D.rowLen i
    · have hiheight := (hheight i).mp hi
      have hilast : i ≤ last := by dsimp [last]; omega
      have hlast : last < height := by dsimp [last]; omega
      have hbpos : 0 < b := (hheight last).mpr hlast
      have hlow : b ≤ D.rowLen i := D.rowLen_anti i last hilast
      have hupp : D.rowLen i ≤ width := D.rowLen_anti 0 i (Nat.zero_le _)
      by_cases hmid : D.rowLen i = b
      · exact Or.inr (Or.inl hmid)
      · right
        right
        by_contra hmax
        exact h ⟨0, i, last, hbpos, by omega, by omega⟩
    · exact Or.inl (by omega)
  refine ⟨a, b, width - b, height - a, ?_⟩
  intro i j
  rw [YoungDiagram.mem_iff_lt_rowLen, Nat.add_sub_of_le hbwidth, Nat.add_sub_of_le haheight]
  have hi := hheight i
  have hitop := htop i
  rcases hrow i with hzero | hmin | hmax <;> omega

end FerrersHook

namespace FerrersHook
open OMA.S_mo_203962

private theorem pair_cap {α : Type*} (S : Set α) {f g : α → ℕ} {i j h w : ℕ}
    (hf : ∀ x ∈ S, i ≤ f x ∧ f x < i+h) (hg : ∀ x ∈ S, j ≤ g x ∧ g x < j+w)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → g x = g y → x = y) : S.ncard ≤ h*w := by
  have bound := Set.ncard_le_ncard_of_injOn (s:=S) (t:=Set.Ico i (i+h) ×ˢ Set.Ico j (j+w))
    (fun x => (f x,g x)) (fun x hx => ⟨hf x hx,hg x hx⟩)
    (fun x hx y hy hxy => hinj x hx y hy (congrArg Prod.fst hxy) (congrArg Prod.snd hxy))
    ((Set.finite_Ico _ _).prod (Set.finite_Ico _ _))
  simpa using bound

private theorem rect_cap {D : YoungDiagram} (S : Set D.cells) (c : D.cells → ℕ) (hc : Proper c)
    {i j h w k : ℕ} (hb : ∀ x ∈ S, i ≤ x.val.1 ∧ x.val.1 < i+h ∧ j ≤ x.val.2 ∧ x.val.2 < j+w ∧ c x < k) :
    S.ncard ≤ min (h*w) (k*min h w) := by
  have hf x hx := (hb x hx).1
  have hf' x hx := (hb x hx).2.1
  have hg x hx := (hb x hx).2.2.1
  have hg' x hx := (hb x hx).2.2.2.1
  have hcol x hx := (hb x hx).2.2.2.2
  have H : S.ncard ≤ h*w := pair_cap S (fun x hx => ⟨hf x hx,hf' x hx⟩) (fun x hx => ⟨hg x hx,hg' x hx⟩)
    (fun _ _ _ _ heq heq' => Subtype.ext (Prod.ext heq heq'))
  have rows : S.ncard ≤ k*h := pair_cap S (i:=0) (fun x hx => ⟨Nat.zero_le _, by simpa using hcol x hx⟩)
    (fun x hx => ⟨hf x hx,hf' x hx⟩) (fun x _ y _ h1 h2 => by by_contra h; exact hc x y h (Or.inl h2) h1)
  have cols : S.ncard ≤ k*w := pair_cap S (i:=0) (fun x hx => ⟨Nat.zero_le _, by simpa using hcol x hx⟩)
    (fun x hx => ⟨hg x hx,hg' x hx⟩) (fun x _ y _ h1 h2 => by by_contra h; exact hc x y h (Or.inr h2) h1)
  exact le_min H (by rcases le_total h w with hle | hle <;> simp_all)

theorem three_cuts {D : YoungDiagram} {a b U V : ℕ}
    (hD : ∀ i j : ℕ, (i,j) ∈ D ↔ (i<a ∧ j<b+U) ∨ (i<a+V ∧ j<b))
    (c : D.cells → ℕ) (hc : Proper c) (k : ℕ) :
    let X := min (a*U) (k*min a U)
    let Y := min (b*V) (k*min b V)
    prefixCount c k ≤ min (a*b+X+Y) (min (a*k+Y) (b*k+X)) := by
  classical
  let C := {x : D.cells | c x < k ∧ x.val.1 < a ∧ x.val.2 < b}
  let R := {x : D.cells | c x < k ∧ b ≤ x.val.2}
  let B := {x : D.cells | c x < k ∧ a ≤ x.val.1}
  have mem (x : D.cells) := (hD x.val.1 x.val.2).mp x.property
  have hC : C.ncard ≤ a*b := (rect_cap C c hc (i:=0) (j:=0) (k:=k) (fun x hx => by
    change c x < k ∧ x.val.1 < a ∧ x.val.2 < b at hx; omega)).trans (min_le_left _ _)
  have hR : R.ncard ≤ min (a*U) (k*min a U) := rect_cap R c hc (i:=0) (j:=b) (fun x hx => by
    change c x < k ∧ b ≤ x.val.2 at hx; have := mem x; omega)
  have hB : B.ncard ≤ min (b*V) (k*min b V) := by
    rw [Nat.mul_comm b V,min_comm b V]; apply rect_cap B c hc (i:=a) (j:=0)
    intro x hx; change c x < k ∧ a ≤ x.val.1 at hx; have := mem x; omega
  have hf : {x : D.cells | c x < k} = (C ∪ R) ∪ B := by
    ext x; simp only [Set.mem_ofPred_eq,C,R,B,Set.mem_union]; omega
  have dis : Disjoint C R := Set.disjoint_left.mpr (by intro x hx hy; exact (Nat.not_le_of_gt hx.2.2) hy.2)
  have hCR : (C ∪ R).ncard = C.ncard+R.ncard := Set.ncard_union_eq dis (Set.toFinite _) (Set.toFinite _)
  have hCB : (C ∪ B).ncard = C.ncard+B.ncard := Set.ncard_union_eq (Set.disjoint_left.mpr (by
    intro x hx hy; exact (Nat.not_le_of_gt hx.2.1) hy.2)) (Set.toFinite _) (Set.toFinite _)
  have rr : (C ∪ R).ncard ≤ k*a := pair_cap _ (i:=0) (j:=0) (f:=c) (g:=fun x => x.val.1)
    (fun x hx => by rcases hx with hx|hx <;> exact ⟨Nat.zero_le _, by simpa using hx.1⟩)
    (fun x hx => by rcases hx with hx|hx; · exact ⟨Nat.zero_le _,by simpa using hx.2.1⟩
                    · have := mem x; have := hx.2; omega)
    (fun x _ y _ h1 h2 => by by_contra h; exact hc x y h (Or.inl h2) h1)
  have cc : (C ∪ B).ncard ≤ k*b := pair_cap _ (i:=0) (j:=0) (f:=c) (g:=fun x => x.val.2)
    (fun x hx => by rcases hx with hx|hx <;> exact ⟨Nat.zero_le _, by simpa using hx.1⟩)
    (fun x hx => by rcases hx with hx|hx; · exact ⟨Nat.zero_le _,by simpa using hx.2.2⟩
                    · have := mem x; have := hx.2; omega)
    (fun x _ y _ h1 h2 => by by_contra h; exact hc x y h (Or.inr h2) h1)
  unfold prefixCount
  rw [hf]; have H := Set.ncard_union_le (C ∪ R) B
  rw [Nat.mul_comm a k,Nat.mul_comm b k]
  dsimp only; omega

end FerrersHook

namespace OMA.R_mo_203962_R2_H2_R1

open OMA.S_mo_203962

/-- Realize the three-rectangle cut profile simultaneously. -/
def H1 : Prop := ∀ (D : YoungDiagram) (a b U V : ℕ),
  (∀ i j : ℕ, (i,j) ∈ D ↔ (i<a ∧ j<b+U) ∨ (i<a+V ∧ j<b)) →
  ∃ c : D.cells → ℕ, Proper c ∧ ∀ k : ℕ,
    let X := min (a*U) (k*min a U)
    let Y := min (b*V) (k*min b V)
    prefixCount c k = min (a*b+X+Y) (min (a*k+Y) (b*k+X))

/-- Residual extension step for at least three distinct positive row lengths. -/
def H2 : Prop := ∀ diagram : YoungDiagram,
  (∃ i j k : ℕ, 0 < diagram.rowLen k ∧ diagram.rowLen k < diagram.rowLen j ∧
    diagram.rowLen j < diagram.rowLen i) → (1, 1) ∈ diagram →
  (¬ ∃ coloring : diagram.cells → ℕ, Proper coloring ∧
    ∀ cell, coloring cell < diagram.rowLen cell.val.1) →
  (¬ ∃ coloring : diagram.cells → ℕ, Proper coloring ∧
    ∀ cell, coloring cell < diagram.colLen cell.val.2) →
  ∀ rank : ℕ, 4 ≤ rank → rank < max (diagram.rowLen 0) (diagram.colLen 0) →
    (∃ coloring : diagram.cells → ℕ, Proper coloring ∧
      ∀ other : diagram.cells → ℕ, Proper other → ∀ cutoff ≤ rank,
        prefixCount other cutoff ≤ prefixCount coloring cutoff) →
    ∃ coloring : diagram.cells → ℕ, Proper coloring ∧
      ∀ other : diagram.cells → ℕ, Proper other → ∀ cutoff ≤ rank + 1,
        prefixCount other cutoff ≤ prefixCount coloring cutoff

theorem main : H1 → H2 → OMA.R_mo_203962_R2.H2 := by
  intro realize residual D hcorner hrow hcol rank hlow hhigh hbefore
  by_cases hthree : ∃ i j k : ℕ, 0 < D.rowLen k ∧ D.rowLen k < D.rowLen j ∧ D.rowLen j < D.rowLen i
  · exact residual D hthree hcorner hrow hcol rank hlow hhigh hbefore
  obtain ⟨a,b,U,V,hD⟩ := FerrersHook.exists_two_step_shape D hthree
  obtain ⟨c,hc,hF⟩ := realize D a b U V hD
  refine ⟨c,hc,fun other hother k _ => ?_⟩
  rw [hF]
  exact FerrersHook.three_cuts hD other hother k

end OMA.R_mo_203962_R2_H2_R1
