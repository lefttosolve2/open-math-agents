import OMAStatements.S_oeis_a261491

/-!
# A261491 on the square grid

The registered statement counts exposed edges, always even. The proposed value
at area three is seven. See the earlier disproofs in #136784, #137279, #154471
and #171532, and danielrjazz's statement review in #163649.

The second part proves the source formula for all positive areas with the
site perimeter. A261491.Site.lower holds without connectivity. The matching
upper bound constructs connected sets by growing the two checkerboard classes.

Source: https://oeis.org/A261491 (Juhani Heino). See Nándor Sieben,
Polyominoes with minimum site-perimeter and full set achievement games,
Theorem 5.3, doi:10.1016/j.ejc.2006.12.008. See also MasonEAX1337's
prior correction and proof referenced from #61481.
Original Lean statement by @stoyanov-x. Formalization by @davidNbreslauer.
-/

/- The edge/site distinction was flagged in upstream issue 163649.
   Reversal pairs each internal oriented edge with an edge in the opposite direction. -/
namespace OMA.S_oeis_a261491

def uphill (e : Cell × Cell) := e.1.1 + e.1.2 < e.2.1 + e.2.2

theorem even_perimeter (S : Finset Cell) : perimeter S % 2 = 0 := by
  classical
  let E := (S.product S).filter (fun e : Cell × Cell => Adjacent e.1 e.2)
  have rev (e : Cell × Cell) (h : e ∈ E) :
      e.swap ∈ E ∧ (uphill e.swap ↔ ¬uphill e) := by
    obtain ⟨m,n⟩ := Finset.mem_filter.mp h
    obtain ⟨a,b⟩ := Finset.mem_product.mp m
    change Adjacent e.1 e.2 at n
    unfold Adjacent at n
    constructor
    · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨b,a⟩,?_⟩
      change Adjacent e.2 e.1
      unfold Adjacent
      omega
    · simp only [uphill,Prod.fst_swap,Prod.snd_swap]
      omega
  have pair : (E.filter uphill).card = (E.filter fun e => ¬uphill e).card := by
    refine Finset.card_bij (fun e _ => e.swap) ?_ ?_ ?_
    · intro e he
      obtain ⟨a,b⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨(rev e a).1,fun g => (rev e a).2.mp g b⟩
    · intro e _ f _ hef
      exact congrArg Prod.swap hef
    · intro e he
      obtain ⟨a,b⟩ := Finset.mem_filter.mp he
      exact ⟨e.swap, Finset.mem_filter.mpr ⟨(rev e a).1,(rev e a).2.mpr b⟩,rfl⟩
  have count := Finset.card_filter_add_card_filter_not (s := E) uphill
  change (4 * S.card - E.card) % 2 = 0
  omega

theorem value_three : Nat.ceil (2 + Real.sqrt (8 * ((3 : ℕ) : ℝ) - 4)) = 7 := by
  have lo : (4 : ℝ) < Real.sqrt 20 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hi : Real.sqrt 20 ≤ 5 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  apply (Nat.ceil_eq_iff (by decide : (7 : ℕ) ≠ 0)).mpr
  norm_num
  constructor <;> linarith

end OMA.S_oeis_a261491

open OMA.S_oeis_a261491 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a261491.main) := by
  intro h
  obtain ⟨S,_,_,eq,_⟩ := h 3 (by decide)
  have even := even_perimeter S
  rw [eq,value_three] at even
  exact absurd even (by decide)

/-! A numerical bound for the two parity classes of a lattice region.
The two expansions have sizes a+x+1 and b+y+1. Each contains the
opposite class, so a large difference between x and y improves the estimate. -/
namespace A261491.Site

theorem bound {a b x y : ℕ} (ha : 4*a ≤ x^2) (hb : 4*b ≤ y^2)
    (hab : a ≤ b + y + 1) (hba : b ≤ a + x + 1) : 8*(a+b) ≤ (x+y)^2 + 4 := by
  by_cases h₁ : x + 2 ≤ y
  · have h : (2*x+2)^2 ≤ (x+y)^2 := Nat.pow_le_pow_left (by omega) _
    nlinarith
  by_cases h₂ : y + 2 ≤ x
  · have h : (2*y+2)^2 ≤ (x+y)^2 := Nat.pow_le_pow_left (by omega) _
    nlinarith
  have prod : 0 ≤ ((x : ℤ) + 2 - y) * ((y : ℤ) + 2 - x) :=
    mul_nonneg (by omega) (by omega)
  have ha' : 4*(a : ℤ) ≤ (x : ℤ)^2 := by exact_mod_cast ha
  have hb' : 4*(b : ℤ) ≤ (y : ℤ)^2 := by exact_mod_cast hb
  have h : 8*((a : ℤ)+b) ≤ ((x : ℤ)+y)^2 + 4 := by linarith
  exact_mod_cast h

theorem ceille {n p : ℕ} (h : 8*n ≤ p^2+4) :
    Nat.ceil (2+Real.sqrt (8*(n : ℝ)-4)) ≤ p+2 := by
  have h' : 8*(n : ℝ) ≤ (p : ℝ)^2 + 4 := by exact_mod_cast h
  have hs : Real.sqrt (8*(n : ℝ)-4) ≤ p :=
    Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,by linarith⟩
  apply Nat.ceil_le.mpr
  rw [Nat.cast_add, Nat.cast_ofNat, add_comm]
  exact add_le_add_left hs _

end A261491.Site

namespace A261491.Site
open Finset

def horizontal (A : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  A ∪ A.image fun p => (p.1 + 1, p.2)

def box (A : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  horizontal A ∪ (horizontal A).image fun p => (p.1, p.2 + 1)

theorem mem_horizontal (A : Finset (ℤ × ℤ)) (z : ℤ × ℤ) :
    z ∈ horizontal A ↔ z ∈ A ∨ (z.1-1,z.2) ∈ A := by
  rw [horizontal, mem_union, mem_image]
  apply or_congr_right
  constructor
  · rintro ⟨⟨x,y⟩,h,rfl⟩
    simpa using h
  · exact fun h => ⟨_, h, by simp⟩

theorem mem_box (A : Finset (ℤ × ℤ)) (z : ℤ × ℤ) :
    z ∈ box A ↔ z ∈ A ∨ (z.1-1,z.2) ∈ A ∨ (z.1,z.2-1) ∈ A ∨ (z.1-1,z.2-1) ∈ A := by
  rw [box, mem_union, mem_image, mem_horizontal, or_assoc]
  apply or_congr_right
  apply or_congr_right
  change _ ↔ (z.1,z.2-1) ∈ A ∨ ((z.1,z.2-1).1-1,(z.1,z.2-1).2) ∈ A
  rw [← mem_horizontal]
  constructor
  · rintro ⟨⟨x,y⟩,h,rfl⟩
    simpa using h
  · exact fun h => ⟨_, h, by simp⟩

/-- In each occupied fiber, translate its maximal element to find a new cell. -/
theorem fiber_growth (A : Finset (ℤ × ℤ)) (x y : ℤ × ℤ → ℤ)
    (step : ℤ × ℤ → ℤ × ℤ) (hx : ∀ p, x p < x (step p)) (hy : ∀ p, y (step p) = y p) :
    A.card + (A.image y).card ≤ (A ∪ A.image step).card := by
  let B := A ∪ A.image step
  have inc : A ⊆ B := subset_union_left
  have sub : A.image y ⊆ (B \ A).image y := by
    intro v hv
    obtain ⟨p,hp,he⟩ := mem_image.mp hv
    obtain ⟨q,hq,mx⟩ := (A.filter fun w => y w = v).exists_max_image x
      ⟨p,mem_filter.mpr ⟨hp,he⟩⟩
    obtain ⟨hqA,hqv⟩ := mem_filter.mp hq
    have e : y (step q) = v := (hy q).trans hqv
    refine mem_image.mpr ⟨step q,mem_sdiff.mpr ⟨mem_union_right _ (mem_image_of_mem step hqA),?_⟩,e⟩
    intro h
    exact (hx q).not_ge (mx (step q) (mem_filter.mpr ⟨h,e⟩))
  have bound := (card_le_card sub).trans card_image_le
  rw [card_sdiff_of_subset inc] at bound
  have le := card_le_card inc
  change _ ≤ B.card
  omega

theorem growth_sum (A : Finset (ℤ × ℤ)) (hA : A.Nonempty) :
    A.card + (A.image Prod.fst).card + (A.image Prod.snd).card + 1 ≤ (box A).card := by
  have one : A.card + (A.image Prod.snd).card ≤ (horizontal A).card :=
    fiber_growth A Prod.fst Prod.snd (fun p => (p.1+1,p.2)) (by intro p; dsimp; omega) (fun _ => rfl)
  have two : (horizontal A).card + ((horizontal A).image Prod.fst).card ≤ (box A).card :=
    fiber_growth _ Prod.snd Prod.fst (fun p => (p.1,p.2+1)) (by intro p; dsimp; omega) (fun _ => rfl)
  obtain ⟨p,hp,mx⟩ := A.exists_max_image Prod.fst hA
  have fresh : p.1+1 ∉ A.image Prod.fst := by
    intro he
    obtain ⟨q,hq,e⟩ := mem_image.mp he
    have h := mx q hq
    omega
  have sub : insert (p.1+1) (A.image Prod.fst) ⊆ (horizontal A).image Prod.fst := by
    intro a ha
    rcases mem_insert.mp ha with rfl|h
    · exact mem_image.mpr ⟨(p.1+1,p.2), (mem_horizontal _ _).mpr (.inr (by simpa using hp)),rfl⟩
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      exact mem_image_of_mem _ ((mem_horizontal _ _).mpr (.inl hq))
  have card := card_le_card sub
  rw [card_insert_of_notMem fresh] at card
  omega

theorem box_growth (A : Finset (ℤ × ℤ)) (hA : A.Nonempty) : A.card + 1 ≤ (box A).card := by
  have h := growth_sum A hA
  omega

theorem box_area (A : Finset (ℤ × ℤ)) (hA : A.Nonempty) :
    4 * A.card ≤ ((box A).card - A.card - 1)^2 := by
  have h := growth_sum A hA
  let X := A.image Prod.fst
  let Y := A.image Prod.snd
  have sub : A ⊆ X ×ˢ Y :=
    fun p hp => mem_product.mpr ⟨mem_image_of_mem _ hp,mem_image_of_mem _ hp⟩
  have bound := card_le_card sub
  rw [card_product] at bound
  have le : X.card + Y.card ≤ (box A).card - A.card - 1 := by unfold X Y; omega
  refine le_trans ?_ (Nat.pow_le_pow_left le 2)
  zify at bound ⊢
  nlinarith [sq_nonneg ((X.card : ℤ) - Y.card)]

end A261491.Site

/-! Expanding a partially filled rectangle. Bounds are inclusive for empty
rows. Transposition and simultaneous sign reversal preserve expansion size. -/
namespace A261491.Site
open Finset

noncomputable def strip (w h t : ℕ) : Finset (ℤ × ℤ) :=
  (Ico 0 (w : ℤ) ×ˢ Ico 0 (h : ℤ)) ∪ (Ico 0 (t : ℤ) ×ˢ {(h : ℤ)})

theorem mem_strip {w h t : ℕ} (z : ℤ × ℤ) :
    z ∈ strip w h t ↔ 0 ≤ z.1 ∧ 0 ≤ z.2 ∧
      ((z.1 < w ∧ z.2 < h) ∨ (z.1 < t ∧ z.2 = h)) := by
  simp only [strip, mem_union, mem_product, mem_Ico, mem_singleton]
  omega

theorem card_strip (w h t : ℕ) : (strip w h t).card = w*h+t := by
  unfold strip
  rw [card_union_of_disjoint]
  · simp [card_product]
  · rw [disjoint_left]
    intro z a b
    simp only [mem_product, mem_Ico, mem_singleton] at a b
    omega

theorem box_strip {w h t : ℕ} (ht : t ≤ w) :
    (box (strip w h t)).card ≤ w*h+t+w+h+2 := by
  have sub : box (strip w h t) ⊆ strip (w+1) (h+1) (t+1) := by
    intro z hz
    simp only [mem_box,mem_strip] at hz ⊢
    omega
  have le := card_le_card sub
  rw [card_strip] at le
  nlinarith

theorem box_rect (w h : ℕ) : (box (strip w h 0)).card ≤ w*h+w+h+1 := by
  have sub : box (strip w h 0) ⊆ strip (w+1) (h+1) 0 := by
    intro z hz
    simp only [mem_box,mem_strip] at hz ⊢
    omega
  have le := card_le_card sub
  rw [card_strip] at le
  nlinarith

theorem mem_image_inv {f : ℤ × ℤ → ℤ × ℤ} (inv : Function.Involutive f)
    {A : Finset (ℤ × ℤ)} {z : ℤ × ℤ} : z ∈ A.image f ↔ f z ∈ A := by
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    rw [inv a]; exact ha
  · intro h
    exact mem_image.mpr ⟨_,h,inv _⟩

theorem box_neg (A : Finset (ℤ × ℤ)) :
    (box (A.image (fun z => (-z.1,-z.2)))).card = (box A).card := by
  let f : ℤ × ℤ → ℤ × ℤ := fun z => (-z.1,-z.2)
  let g : ℤ × ℤ → ℤ × ℤ := fun z => (1-z.1,1-z.2)
  have fi : Function.Involutive f := by intro z; simp [f]
  have gi : Function.Involutive g := by intro z; simp [g]
  have eq : box (A.image f) = (box A).image g := by
    ext z
    simp only [mem_box,mem_image_inv fi,mem_image_inv gi]
    have one (x : ℤ) : 1 - x - 1 = -x := by omega
    simp only [f,g,one,neg_sub]
    tauto
  change (box (A.image f)).card = _
  rw [eq,card_image_of_injective _ gi.injective]

end A261491.Site

namespace A261491.Site
open OMA.S_oeis_a261491
def evenCell (z : Cell) : Cell := (z.1+z.2+2,z.1-z.2)
def oddCell (z : Cell) : Cell := (z.1+z.2+1,z.1-z.2)
def region (A B : Finset Cell) : Finset Cell := A.image evenCell ∪ B.image oddCell
theorem eo (a b : Cell) : Adjacent (evenCell a) (oddCell b) ↔
    (b.1 = a.1 ∨ b.1 = a.1+1) ∧ (b.2 = a.2 ∨ b.2 = a.2+1) := by
  simp only [Adjacent,evenCell,oddCell]
  omega
theorem rev {a b : Cell} (h : Adjacent a b) : Adjacent b a := by
  unfold Adjacent at *
  omega
end A261491.Site

/-! Site boundary counts each exterior neighbor once. Sorting by checkerboard
color converts all four neighbor directions into a single box expansion. -/
namespace A261491.Site
open Finset OMA.S_oeis_a261491

def neighbors (S : Finset Cell) : Finset Cell :=
  S.biUnion fun p => {(p.1+1,p.2),(p.1-1,p.2),(p.1,p.2+1),(p.1,p.2-1)}

def sitePerimeter (S : Finset Cell) := (neighbors S \ S).card

theorem mem_neighbors (z : Cell) (S : Finset Cell) :
    z ∈ neighbors S ↔ ∃ x ∈ S, Adjacent x z := by
  simp only [neighbors, mem_biUnion, mem_insert, mem_singleton]
  apply exists_congr
  intro p
  apply and_congr_right
  intro _
  simp only [Prod.ext_iff,Adjacent]
  omega

theorem eo_parity (p : Cell) : ∃ z : Cell, p = evenCell z ∨ p = oddCell z := by
  by_cases e : (p.1+p.2)%2=0
  · exact ⟨((p.1+p.2)/2-1,(p.1-p.2)/2-1),Or.inl (by
      simp only [evenCell,Prod.ext_iff]; omega)⟩
  · exact ⟨((p.1+p.2)/2,(p.1-p.2)/2),Or.inr (by
      simp only [oddCell,Prod.ext_iff]; omega)⟩

theorem region_all (S : Finset Cell) : ∃ A B, S = region A B := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,∅,by simp [region]⟩
  | @insert p S _ ih =>
    obtain ⟨A,B,rfl⟩ := ih
    obtain ⟨z,rfl|rfl⟩ := eo_parity p
    · refine ⟨insert z A,B,?_⟩
      ext; simp [region]
    · refine ⟨A,insert z B,?_⟩
      ext; simp [region]

theorem region_card (A B : Finset Cell) : (region A B).card = A.card+B.card := by
  have el : Function.Injective evenCell := by
    intro p q h
    simp only [evenCell,Prod.ext_iff] at h ⊢
    omega
  have ol : Function.Injective oddCell := by
    intro p q h
    simp only [oddCell,Prod.ext_iff] at h ⊢
    omega
  have dj : Disjoint (A.image evenCell) (B.image oddCell) := by
    rw [disjoint_left]
    intro p ha hb
    obtain ⟨a,_,rfl⟩ := mem_image.mp ha
    obtain ⟨b,_,e⟩ := mem_image.mp hb
    simp only [oddCell,evenCell,Prod.ext_iff] at e
    omega
  rw [region,card_union_of_disjoint dj,card_image_of_injective _ el,card_image_of_injective _ ol]

def neg (z : Cell) : Cell := (-z.1,-z.2)
def back (B : Finset Cell) : Finset Cell := (box (B.image neg)).image neg

theorem inv_neg : Function.Involutive neg := by
  intro z
  simp [neg]

theorem back_card (B : Finset Cell) : (back B).card = (box B).card := by
  rw [back,card_image_of_injective _ inv_neg.injective]
  exact box_neg B

theorem hitA (A : Finset Cell) (b : Cell) :
    b ∈ box A ↔ ∃ a ∈ A, Adjacent (evenCell a) (oddCell b) := by
  rw [mem_box]
  constructor
  · rintro (h|h|h|h)
    all_goals exact ⟨_,h,(eo _ _).mpr (by omega)⟩
  · rintro ⟨a,h,e⟩
    rw [eo] at e
    have f : b = a ∨ (b.1-1,b.2) = a ∨ (b.1,b.2-1) = a ∨ (b.1-1,b.2-1) = a := by
      simp only [Prod.ext_iff]; omega
    rcases f with f|f|f|f <;> rw [f] <;> tauto

theorem hitB (B : Finset Cell) (a : Cell) :
    a ∈ back B ↔ ∃ b ∈ B, Adjacent (evenCell a) (oddCell b) := by
  rw [back,mem_image_inv inv_neg,hitA]
  constructor
  · rintro ⟨c,h,e⟩
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    simp only [eo,neg] at e
    exact ⟨b,hb,(eo _ _).mpr (by omega)⟩
  · rintro ⟨b,h,e⟩
    rw [eo] at e
    exact ⟨_,mem_image_of_mem neg h,(eo _ _).mpr (by simp only [neg]; omega)⟩

theorem neighbors_region (A B : Finset Cell) :
    neighbors (region A B) = region (back B) (box A) := by
  ext z
  rw [mem_neighbors]
  constructor
  · rintro ⟨x,h,adj⟩
    obtain ⟨p,rfl|rfl⟩ := eo_parity z
    · rcases mem_union.mp h with a|b
      · obtain ⟨q,_,rfl⟩ := mem_image.mp a
        simp only [Adjacent,evenCell] at adj
        omega
      · obtain ⟨q,hq,rfl⟩ := mem_image.mp b
        exact mem_union_left _ (mem_image_of_mem _ ((hitB _ _).mpr ⟨_,hq,rev adj⟩))
    · rcases mem_union.mp h with a|b
      · obtain ⟨q,hq,rfl⟩ := mem_image.mp a
        exact mem_union_right _ (mem_image_of_mem _ ((hitA _ _).mpr ⟨_,hq,adj⟩))
      · obtain ⟨q,_,rfl⟩ := mem_image.mp b
        simp only [Adjacent,oddCell] at adj
        omega
  · intro h
    rcases mem_union.mp h with a|b
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp a
      obtain ⟨q,hq,e⟩ := (hitB _ _).mp hp
      exact ⟨_,mem_union_right _ (mem_image_of_mem oddCell hq),rev e⟩
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp b
      obtain ⟨q,hq,e⟩ := (hitA _ _).mp hp
      exact ⟨_,mem_union_left _ (mem_image_of_mem evenCell hq),e⟩

end A261491.Site

/-! A path to the origin alternates between the two diagonal grids. -/
namespace A261491.Site
open OMA.S_oeis_a261491

private abbrev Walk (S : Finset Cell) :=
  Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ Adjacent a b)

private theorem backwards {S : Finset Cell} {x y : Cell} (h : Walk S x y) : Walk S y x := by
  induction h with
  | refl => exact .refl
  | tail _ q ih => exact .head ⟨q.2.1,q.1,rev q.2.2⟩ ih

theorem connected {A B : Finset Cell} (h0 : (0,0) ∈ A)
    (nonnegB : ∀ z ∈ B, 0 ≤ z.1 ∧ 0 ≤ z.2)
    (sub : A ⊆ B)
    (cover : ∀ z ∈ B, (max 0 (z.1-1),max 0 (z.2-1)) ∈ A) :
    IsPolyomino (region A B) := by
  have ev (z : Cell) (hz : z ∈ A) : evenCell z ∈ region A B :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨z,hz,rfl⟩))
  have od (z : Cell) (hz : z ∈ B) : oddCell z ∈ region A B :=
    Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨z,hz,rfl⟩))
  let pred (z : Cell) : Cell := (max 0 (z.1-1),max 0 (z.2-1))
  have back (z : Cell) (hz : z ∈ B) :
      Walk (region A B) (oddCell z) (evenCell (pred z)) := by
    refine .single ⟨od _ hz,ev _ (cover z hz),rev ((eo _ _).mpr ?_)⟩
    obtain ⟨hx,hy⟩ := nonnegB z hz
    simp only [pred]
    omega
  have link (n : ℕ) (z : Cell) (hz : z ∈ A) (bound : z.1 + z.2 ≤ n) :
      Walk (region A B) (evenCell z) (evenCell (0,0)) := by
    obtain ⟨hx,hy⟩ := nonnegB z (sub hz)
    induction n generalizing z with
    | zero =>
      have e : z = (0,0) := Prod.ext (by dsimp; omega) (by dsimp; omega)
      rw [e]
    | succ n ih =>
      by_cases e : z = (0,0)
      · rw [e]
      have small : (pred z).1 + (pred z).2 ≤ n := by
        have ne : z.1 ≠ 0 ∨ z.2 ≠ 0 := by
          by_contra! h
          exact e (Prod.ext h.1 h.2)
        simp only [pred]
        omega
      apply Relation.ReflTransGen.head ⟨ev _ hz, od _ (sub hz), (eo _ _).mpr ⟨Or.inl rfl, Or.inl rfl⟩⟩
      exact (back z (sub hz)).trans
        (ih (pred z) (cover z (sub hz)) small (le_max_left _ _) (le_max_left _ _))
  have center (z : Cell) (hz : z ∈ A) : Walk (region A B) (evenCell z) (evenCell (0,0)) :=
    link (z.1 + z.2).toNat z hz (by omega)
  have all (x : Cell) (hx : x ∈ region A B) : Walk (region A B) x (evenCell (0,0)) := by
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      exact center _ hz
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      exact (back z hz).trans (center _ (cover z hz))
  exact ⟨⟨_,ev _ h0⟩, fun x hx y hy => (all x hx).trans (backwards (all y hy))⟩

end A261491.Site

/-! The four increments in each expansion of a pair of squares. -/
namespace A261491.Site

inductive Step (n p : ℕ) : Prop where
  | one (hn : n = 1) (hp : 4 ≤ p)
  | s0 (hn : n = 2) (hp : 6 ≤ p)
  | s1 (k t : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t) (hw : t ≤ k)
      (hn : n = 2*k*k+t) (hp : 4*k+2+1 ≤ p)
  | s2 (k t : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t) (hw : t ≤ k+1)
      (hn : n = 2*k*k+k+t) (hp : 4*k+2+2 ≤ p)
  | s3 (k t : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t) (hw : t ≤ k)
      (hn : n = k*k+(k+1)*(k+1)+t) (hp : 4*k+2+3 ≤ p)
  | s4 (k t : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t) (hw : t ≤ k+1)
      (hn : n = (k+1)*(k+1)+(k+1)*k+t) (hp : 4*k+2+4 ≤ p)

theorem interval (n : ℕ) (hn : 1 ≤ n) :
    ∃ k : ℕ, 2*k*k < n ∧ n ≤ 2*(k+1)*(k+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      exact ⟨0,by decide,by decide⟩
    obtain ⟨k,lo,hi⟩ := ih (by omega)
    by_cases g : n = 2*(k+1)*(k+1)
    · exact ⟨k+1,by omega,by nlinarith⟩
    · exact ⟨k,by omega,by omega⟩

theorem threshold {n q : ℕ} (h : q^2 + 4 < 8*n) :
    q + 3 ≤ Nat.ceil (2 + Real.sqrt (8*(n : ℝ)-4)) := by
  have h' : (q : ℝ)^2 + 4 < 8*(n : ℝ) := by exact_mod_cast h
  have hs := (Real.lt_sqrt (Nat.cast_nonneg (α := ℝ) q)).mpr
    (show (q : ℝ)^2 < 8*(n : ℝ)-4 by linarith)
  show q+2 < Nat.ceil (2 + Real.sqrt (8*(n : ℝ)-4))
  apply Nat.lt_ceil.mpr
  rw [Nat.cast_add, Nat.cast_ofNat]
  linarith

theorem steps (n : ℕ) (hn : 1 ≤ n) :
    Step n (Nat.ceil (2+Real.sqrt (8*(n : ℝ)-4))) := by
  by_cases one : n = 1
  · exact .one one (threshold (q := 1) (by omega))
  by_cases two : n = 2
  · exact .s0 two (threshold (q := 3) (by omega))
  obtain ⟨k,lo,hi⟩ := interval n hn
  have hk : 1 ≤ k := by
    by_contra! e
    have : k = 0 := by omega
    subst k
    omega
  by_cases c1 : n ≤ 2*k*k+k
  · exact .s1 k (n-2*k*k) hk (by omega) (by omega) (by omega)
      (threshold (q := 4*k) (by nlinarith))
  by_cases c2 : n ≤ k*k+(k+1)*(k+1)
  · exact .s2 k (n-(2*k*k+k)) hk (by omega)
      (by have : n ≤ 2*k*k+k+(k+1) := by nlinarith
          omega)
      (by omega) (threshold (q := 4*k+1) (by nlinarith))
  by_cases c3 : n ≤ (k+1)*(k+1)+(k+1)*k
  · exact .s3 k (n-(k*k+(k+1)*(k+1))) hk (by omega)
      (by have : n ≤ k*k+(k+1)*(k+1)+k := by nlinarith
          omega)
      (by omega) (threshold (q := 4*k+2) (by nlinarith))
  · exact .s4 k (n-((k+1)*(k+1)+(k+1)*k)) hk (by omega)
      (by have : n ≤ (k+1)*(k+1)+(k+1)*k+(k+1) := by nlinarith
          omega)
      (by omega) (threshold (q := 4*k+3) (by nlinarith))

end A261491.Site

namespace A261491.Site
open OMA.S_oeis_a261491 Finset

theorem whole (A B : Finset Cell) :
    sitePerimeter (region A B) + (A.card+B.card) =
    (back B ∪ A).card + (box A ∪ B).card := by
  have u : neighbors (region A B) ∪ region A B = region (back B ∪ A) (box A ∪ B) := by
    rw [neighbors_region]
    simp only [region,image_union]
    ac_rfl
  have c := card_union_add_card_inter (neighbors (region A B)) (region A B)
  rw [u,region_card,region_card] at c
  have d := card_sdiff_add_card_inter (neighbors (region A B)) (region A B)
  unfold sitePerimeter
  omega

theorem estimate {A : Finset Cell} {u : ℕ} (gu : (box A).card ≤ u) (pu : 0 < u) :
    A.card+1 ≤ u ∧ 4*A.card ≤ (u-A.card-1)^2 := by
  by_cases ha : 0 < A.card
  · have h := card_pos.mp ha
    exact ⟨(box_growth _ h).trans gu, le_trans (box_area _ h) (Nat.pow_le_pow_left (by omega) _)⟩
  · rw [show A.card = 0 by omega]
    simp
    exact pu

/-- The lower bound even allows disconnected regions. -/
theorem lower (S : Finset Cell) (hS : S.Nonempty) :
    Nat.ceil (2 + Real.sqrt (8*(S.card : ℝ)-4)) ≤ sitePerimeter S := by
  obtain ⟨A,B,rfl⟩ := region_all S
  have pos := card_pos.mpr hS
  rw [region_card] at pos ⊢
  let u := (box A ∪ B).card
  let v := (back B ∪ A).card
  have a : A.card ≤ v := card_le_card subset_union_right
  have b : B.card ≤ u := card_le_card subset_union_right
  have f : (box A).card ≤ u := card_le_card subset_union_left
  have g : (box B).card ≤ v := by
    rw [← back_card]
    exact card_le_card subset_union_left
  have up : 0 < u := by
    by_cases e : 0 < A.card
    · have := box_growth _ (card_pos.mp e)
      omega
    · omega
  have vp : 0 < v := by
    by_cases e : 0 < B.card
    · have := box_growth _ (card_pos.mp e)
      omega
    · omega
  obtain ⟨ha,xa⟩ := estimate f up
  obtain ⟨hb,xb⟩ := estimate g vp
  have num := bound xa xb (by omega) (by omega)
  have sz : sitePerimeter (region A B) + (A.card+B.card) = v + u := whole A B
  exact (ceille num).trans (by omega)

theorem prepared {A B : Finset Cell} (h0 : (0,0) ∈ A)
    (nonnegB : ∀ z ∈ B, 0 ≤ z.1 ∧ 0 ≤ z.2) (sub : A ⊆ B)
    (cover : ∀ z ∈ B, (max 0 (z.1-1),max 0 (z.2-1)) ∈ A) :
    IsPolyomino (region A B) ∧ (region A B).card = A.card+B.card ∧
    sitePerimeter (region A B) + (A.card+B.card) = (box A).card+(box B).card := by
  refine ⟨connected h0 nonnegB sub cover,region_card _ _,?_⟩
  have ua : back B ∪ A = back B := by
    apply union_eq_left.mpr
    intro a ha
    exact (hitB _ _).mpr ⟨_,sub ha,(eo _ _).mpr ⟨Or.inl rfl,Or.inl rfl⟩⟩
  have ub : box A ∪ B = box A := by
    apply union_eq_left.mpr
    intro b hb
    obtain ⟨hx,hy⟩ := nonnegB b hb
    exact (hitA _ _).mpr ⟨_,cover b hb,(eo _ _).mpr (by dsimp; omega)⟩
  rw [whole,ua,ub,back_card,add_comm]

theorem singleton : ∃ S : Finset Cell, IsPolyomino S ∧ S.card = 1 ∧ sitePerimeter S ≤ 4 := by
  refine ⟨{(0,0)},⟨by simp,?_⟩,card_singleton _,by decide⟩
  intro a ha b hb
  rw [mem_singleton.mp ha,mem_singleton.mp hb]

end A261491.Site

/-! At each order, fill one strip on one of the two parity classes.
The bound depends only on the current strip, so different orders need
not use the same orientation. -/
namespace A261491.Site
open OMA.S_oeis_a261491

theorem from_strips {n p : ℕ} (w h t u v s : ℕ)
    (start : ((0,0) : Cell) ∈ strip w h t)
    (sub : strip w h t ⊆ strip u v s)
    (cover : ∀ z ∈ strip u v s, (max 0 (z.1-1),max 0 (z.2-1)) ∈ strip w h t)
    (area : w*h+t+(u*v+s) = n)
    (cost : (box (strip w h t)).card + (box (strip u v s)).card ≤ p + n) :
    ∃ S : Finset Cell, IsPolyomino S ∧ S.card = n ∧ sitePerimeter S ≤ p := by
  have nonneg : ∀ z ∈ strip u v s, 0 ≤ z.1 ∧ 0 ≤ z.2 := by
    intro z hz
    obtain ⟨hx,hy,_⟩ := (mem_strip _).mp hz
    exact ⟨hx,hy⟩
  obtain ⟨g,k,m⟩ := prepared start nonneg sub cover
  rw [card_strip,card_strip,area] at k m
  exact ⟨_,g,k,by omega⟩

theorem upper_step {n p : ℕ} (hs : Step n p) :
    ∃ S : Finset Cell, IsPolyomino S ∧ S.card = n ∧ sitePerimeter S ≤ p := by
  cases hs with
  | one hn hp =>
    obtain ⟨S,g,h,f⟩ := singleton
    exact ⟨S,g,h.trans hn.symm,le_trans f hp⟩
  | s0 hn hp =>
    apply from_strips 1 1 0 1 1 0
    · simp [mem_strip]
    · exact Finset.Subset.refl _
    · intro z hz
      simp only [mem_strip] at hz ⊢
      omega
    · omega
    · have := box_rect 1 1
      omega
  | s1 k t hk ht hw hn hp =>
    apply from_strips k k 0 k k t
    · simp only [mem_strip]; omega
    · intro z hz
      simp only [mem_strip] at hz ⊢
      omega
    · intro z hz
      simp only [mem_strip] at hz ⊢
      omega
    · nlinarith
    · nlinarith [box_rect k k, box_strip (h:=k) hw]
  | s2 k t hk ht hw hn hp =>
    apply from_strips k k 0 (k+1) k t
    · simp only [mem_strip]; omega
    · intro z hz
      simp only [mem_strip] at hz ⊢
      omega
    · intro z hz
      simp only [mem_strip] at hz ⊢
      omega
    · nlinarith
    · nlinarith [box_rect k k, box_strip (h:=k) hw]
  | s3 k t hk ht hw hn hp =>
    apply from_strips k k t (k+1) (k+1) 0
    · simp only [mem_strip]; omega
    · intro z hz
      simp only [mem_strip] at hz ⊢
      omega
    · intro z hz
      simp only [mem_strip] at hz ⊢
      omega
    · nlinarith
    · nlinarith [box_rect (k+1) (k+1), box_strip (h:=k) hw]
  | s4 k t hk ht hw hn hp =>
    apply from_strips (k+1) k t (k+1) (k+1) 0
    · simp only [mem_strip]; omega
    · intro z hz
      simp only [mem_strip] at hz ⊢
      omega
    · intro z hz
      simp only [mem_strip] at hz ⊢
      omega
    · nlinarith
    · nlinarith [box_rect (k+1) (k+1), box_strip (h:=k) hw]

theorem upper (n : ℕ) (hn : 1 ≤ n) :
    ∃ S : Finset Cell, IsPolyomino S ∧ S.card = n ∧
      sitePerimeter S ≤ Nat.ceil (2+Real.sqrt (8*(n : ℝ)-4)) :=
  upper_step (steps n hn)

end A261491.Site

namespace A261491.Site
open OMA.S_oeis_a261491

/-- The corrected statement measures distinct outside neighbors. -/
def IsMinimumSitePerimeter (n p : ℕ) : Prop :=
  ∃ S : Finset Cell, IsPolyomino S ∧ S.card = n ∧ sitePerimeter S = p ∧
    ∀ T : Finset Cell, IsPolyomino T → T.card = n → p ≤ sitePerimeter T

theorem site_formula (n : ℕ) (hn : 1 ≤ n) :
    IsMinimumSitePerimeter n (Nat.ceil (2 + Real.sqrt (8 * (n : ℝ) - 4))) := by
  obtain ⟨S,hs,e,le⟩ := upper n hn
  have ge := lower S hs.1
  rw [e] at ge
  refine ⟨S,hs,e,le_antisymm le ge,?_⟩
  intro T ht eq
  have h := lower T ht.1
  rwa [eq] at h

end A261491.Site
