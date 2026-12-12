import OMAStatements.S_oeis_a312549
import Mathlib

/- For the Gal.4.61.1 tiling, reorder the seven vertex types as rows. Adjacent
rows support a vertical step and sometimes also a diagonal step. w counts
the diagonal choices available on the way from height zero (with sign). -/
namespace OMA.S_oeis_a312549.Layers
open Finset

abbrev Point := ℤ × ℤ

def slot : Fin 7 → ℤ := ![0,1,6,2,5,3,4]
def offset : Fin 7 → ℤ := ![0,0,1,0,1,1,1]

def coord (v : Vertex) : Point :=
  (7*v.2.1+slot v.2.2, v.1+v.2.1+offset v.2.2)

theorem injective : Function.Injective coord := by
  rintro ⟨x,y,i⟩ ⟨u,v,j⟩ h
  have slot_bounds : ∀ k : Fin 7, 0 ≤ slot k ∧ slot k < 7 := by decide
  have unique : ∀ k l : Fin 7, slot k = slot l → k = l := by decide
  simp only [coord, Prod.mk.injEq] at h
  have := slot_bounds i
  have hj := slot_bounds j
  have same := unique i j (by omega)
  subst j
  exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) rfl)

def w (h : ℤ) := (h+4)/7 + (h+2)/7

def link (p q : Point) : Prop :=
  (q.1 = p.1 ∧ (q.2 = p.2+1 ∨ q.2 = p.2-1)) ∨
  (q.1 = p.1+1 ∧ (q.2 = p.2 ∨ q.2 = p.2 + (w (p.1+1)-w p.1))) ∨
  (q.1 = p.1-1 ∧ (q.2 = p.2 ∨ q.2 = p.2 - (w p.1-w (p.1-1))))

-- Compare the seven finite lists of displacements before translating them.
-- This avoids case splitting on all coordinates at every vertex.
def move (i : Fin 7) (d : Vertex) : Point :=
  (7*d.2.1+slot d.2.2-slot i, d.1+d.2.1+offset d.2.2-offset i)

def directions (i : Fin 7) : List Point :=
  [(0,1), (0,-1), (1,0), (1,w (slot i+1)-w (slot i)), (-1,0),
   (-1,-(w (slot i)-w (slot i-1)))]

lemma finite_moves : ∀ i : Fin 7,
    (∀ p ∈ (adj i).map (move i), p ∈ directions i) ∧
    (∀ p ∈ directions i, p ∈ (adj i).map (move i)) := by decide +kernel

lemma periodic (y t : ℤ) : w (7*y+t) = 2*y+w t := by
  unfold w
  omega

lemma on_list (v : Vertex) (p : Point) :
    p ∈ (neighbors v).image coord ↔
      ∃ d ∈ adj v.2.2, coord (v.1+d.1,v.2.1+d.2.1,d.2.2) = p := by
    rw [mem_image]
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
      exact ⟨d, hd, rfl⟩
    · rintro ⟨d,hd,rfl⟩
      exact ⟨_,List.mem_toFinset.mpr (List.mem_map.mpr ⟨d,hd,rfl⟩),rfl⟩

lemma in_moves (v : Vertex) (p : Point) :
    p ∈ (neighbors v).image coord ↔
      (p.1 - (coord v).1, p.2 - (coord v).2) ∈ directions v.2.2 := by
  let i := v.2.2
  let delta := (p.1 - (coord v).1, p.2 - (coord v).2)
  have shift (d : Vertex) : coord (v.1+d.1,v.2.1+d.2.1,d.2.2) = p ↔ move i d = delta := by
    rw [Prod.ext_iff,Prod.ext_iff]
    dsimp only [move, delta, coord, i]
    omega
  have eq : delta ∈ (adj i).map (move i) ↔ delta ∈ directions i :=
    ⟨(finite_moves i).1 _,(finite_moves i).2 _⟩
  rw [on_list]
  simp only [shift]
  change (∃ d ∈ adj i, move i d = delta) ↔ _
  rw [← List.mem_map, eq]

private lemma diff_form (a b x y u d : ℤ) :
    (((x-a,y-b) : Point) ∈ [(0,1),(0,-1),(1,0),(1,u),(-1,0),(-1,-d)]) ↔
    ((x=a ∧ (y=b+1 ∨ y=b-1)) ∨ (x=a+1 ∧ (y=b ∨ y=b+u)) ∨
      (x=a-1 ∧ (y=b ∨ y=b-d))) := by
  have diff (p q r : ℤ) : p-q=r ↔ p=q+r := by omega
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    diff, add_zero, ← sub_eq_add_neg, and_or_left, or_assoc]

theorem links (v : Vertex) (p : Point) :
    p ∈ (neighbors v).image coord ↔ link (coord v) p := by
  let i := v.2.2
  have plus : w ((coord v).1+1)-w (coord v).1 = w (slot i+1)-w (slot i) := by
    dsimp [coord, i]
    rw [add_assoc,periodic,periodic]
    omega
  have minus : w (coord v).1-w ((coord v).1-1) = w (slot i)-w (slot i-1) := by
    dsimp [coord, i]
    rw [add_sub_assoc,periodic,periodic]
    omega
  rw [in_moves, link, plus, minus]
  exact diff_form _ _ _ _ _ _

-- Written as six linear inequalities so the change along one edge is explicit.
def inside (n : ℤ) (p : Point) : Prop :=
  -n ≤ p.1 ∧ p.1 ≤ n ∧ p.1-n ≤ p.2 ∧ w p.1-p.1-n ≤ p.2 ∧
  p.2 ≤ p.1+n ∧ p.2 ≤ w p.1-p.1+n

lemma rise (h : ℤ) : w h ≤ w (h+1) ∧ w (h+1) ≤ w h+1 := by
  unfold w
  omega

lemma extend {p q : Point} {n : ℤ} (hp : inside n p) (e : link p q) :
    inside (n+1) q := by
  unfold inside at *
  rcases e with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · rw [a]; omega
  · have := rise p.1
    rw [a]; omega
  · have := rise (p.1-1)
    rw [show p.1-1+1=p.1 by omega] at this
    rw [a]; omega

lemma sign (h : ℤ) : (0 ≤ h → 0 ≤ w h ∧ w h ≤ h) ∧ (h ≤ 0 → h ≤ w h ∧ w h ≤ 0) := by
  unfold w
  omega

-- When an extreme row is added we can choose the final diagonal step.
-- On older rows only the two boundary points require a horizontal step.
set_option maxHeartbeats 800000 in
lemma back {n : ℤ} (hn : 0 ≤ n) {p : Point} (hp : inside (n+1) p) :
    inside n p ∨ ∃ q, inside n q ∧ link q p := by
  rcases p with ⟨h,z⟩
  simp only [inside] at hp
  have a := sign h
  by_cases top : h = n+1
  · right
    subst h
    have := rise n
    have b := sign n
    by_cases le : z ≤ w n
    · exact ⟨(n,z), by simp only [inside]; omega,
        Or.inr (.inl ⟨rfl,.inl rfl⟩)⟩
    · exact ⟨(n,w n), by simp only [inside]; omega,
        Or.inr (.inl ⟨rfl,.inr (by dsimp; omega)⟩)⟩
  by_cases bot : h = -n-1
  · right
    subst h
    have := rise (-n-1)
    rw [show -n-1+1 = -n by omega] at this
    have b := sign (-n)
    by_cases ge : w (-n) ≤ z
    · exact ⟨(-n,z), by simp only [inside]; omega,
        Or.inr (.inr ⟨rfl,.inl rfl⟩)⟩
    · exact ⟨(-n,w (-n)), by simp only [inside]; omega,
        Or.inr (.inr ⟨rfl,.inr (by dsimp; omega)⟩)⟩
  by_cases left : z < h-n ∨ z < w h-h-n
  · exact .inr ⟨(h,z+1), by simp only [inside]; omega,
      Or.inl ⟨rfl,.inr (by dsimp; omega)⟩⟩
  by_cases right : h+n < z ∨ w h-h+n < z
  · exact .inr ⟨(h,z-1), by simp only [inside]; omega,
      Or.inl ⟨rfl,.inl (by dsimp; omega)⟩⟩
  exact .inl (by simp only [inside]; omega)

theorem balls (n : ℕ) (p : Point) : p ∈ (ball n).image coord ↔ inside n p := by
  induction n generalizing p with
  | zero =>
    rcases p with ⟨h,z⟩
    simp [ball,coord,slot,offset,inside,w]
    omega
  | succ n ih =>
    rw [ball, image_union, mem_union, ih, Nat.cast_succ]
    constructor
    · rintro (h|h)
      · unfold inside at *
        omega
      obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      obtain ⟨v,hv,hvu⟩ := mem_biUnion.mp hu
      exact extend ((ih _).mp (mem_image_of_mem _ hv))
        ((links v _).mp (mem_image_of_mem _ hvu))
    · intro h
      rcases back (Nat.cast_nonneg n) h with pold|⟨q,hq,e⟩
      · exact .inl pold
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ((ih _).mpr hq)
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ((links v p).mpr e)
      exact .inr (mem_image.mpr ⟨u,mem_biUnion.mpr ⟨v,hv,hu⟩,rfl⟩)

noncomputable def row (n h : ℤ) : Finset Point :=
  ({h} : Finset ℤ) ×ˢ Icc (max (h-n) (w h-h-n)) (min (h+n) (w h-h+n))

lemma row_count (n h : ℤ) (hl : -n ≤ h) (hu : h ≤ n) :
    ((row n h).card : ℤ) = 2*(n-max h (-h))+max (w h) (-w h)+1 := by
  have := sign h
  rw [row, card_product, card_singleton, one_mul, Int.card_Icc]
  omega

def volume (n h : ℤ) := 2*(n-max h (-h))+max (w h) (-w h)+1

lemma total (n : ℕ) : ((ball n).card : ℤ) =
    ∑ h ∈ Icc (-(n:ℤ)) n, volume n h := by
  have eq : (ball n).image coord = (Icc (-(n:ℤ)) n).biUnion (row n) := by
    ext ⟨h,z⟩
    rw [balls]
    simp [mem_biUnion, inside, row, and_assoc]
    omega
  have dis : Set.PairwiseDisjoint (↑(Icc (-(n:ℤ)) n) : Set ℤ) (row n) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro p a b
    exact hij ((mem_singleton.mp (mem_product.mp a).1).symm.trans
      (mem_singleton.mp (mem_product.mp b).1))
  rw [← card_image_of_injective _ injective,eq,card_biUnion dis,Nat.cast_sum]
  exact sum_congr rfl fun h hh => row_count _ _ (mem_Icc.mp hh).1 (mem_Icc.mp hh).2

def count (n : ℤ) := 4*n+w n-w (-n)

theorem formula (n : ℕ) : a (n+1) = count (n+1) := by
  rw [a,total,total,Nat.cast_succ]
  let m : ℤ := n
  let S := Icc (-m) m
  have hn : 0 ≤ m := Nat.cast_nonneg n
  have parts : Icc (-(m+1)) (m+1) = insert (-(m+1)) (insert (m+1) S) := by
    ext x
    simp [S]
    omega
  have inner : ∑ h ∈ S, volume (m+1) h = ∑ h ∈ S, volume m h + 2*S.card := by
    rw [show 2*(S.card:ℤ) = ∑ _ ∈ S, (2:ℤ) by simp [mul_comm],← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold volume
    ring
  have sc : (S.card : ℤ) = 2*m+1 := by rw [show S = Icc (-m) m from rfl, Int.card_Icc]; omega
  have low := (sign (-(m+1))).2 (by omega)
  have high := (sign (m+1)).1 (by omega)
  change (∑ h ∈ Icc (-(m+1)) (m+1), volume (m+1) h) - (∑ h ∈ S, volume m h) = count (m+1)
  rw [parts,sum_insert (by simp [S]; omega),sum_insert (by simp [S]),inner,sc]
  unfold count volume
  omega

theorem recurrence (n : ℕ) (hn : 8 < n) :
    a n = a (n-1) + a (n-7) - a (n-8) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+9 := ⟨n-9, by omega⟩
  change a (k+8+1) = a (k+7+1) + a (k+1+1) - a (k+1)
  rw [formula,formula,formula,formula]
  unfold count w
  omega

end OMA.S_oeis_a312549.Layers

open OMA.S_oeis_a312549 OMA.S_oeis_a312549.Layers PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a312549.main := by
  refine ⟨recurrence, ?_⟩
  -- Coefficient comparison adapted from the generating function proof in
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/857317f8ff235edc167ac585df4013b58ff6970c/proofs/oeis-a315511.lean
  have left : mk a * (X^8 - X^7 - X + 1 : PowerSeries ℤ) =
      mk a - mk a * X^1 - mk a * X^7 + mk a * X^8 := by ring
  have right : (X^8 + 3*X^7 + 4*X^6 + 6*X^5 + 4*X^4 + 6*X^3 + 4*X^2 + 3*X + 1 :
      PowerSeries ℤ) = C 1 + X^1*C 3 + X^2*C 4 + X^3*C 6 + X^4*C 4 + X^5*C 6 +
      X^6*C 4 + X^7*C 3 + X^8*C 1 := by
    simp only [map_one,map_ofNat]
    ring
  rw [left,right]
  ext n
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_X_pow, coeff_mul_C, coeff_C]
  by_cases h : 8 < n
  · have r := recurrence n h
    simp only [if_pos (show 8 ≤ n by omega), if_pos (show 7 ≤ n by omega),
      if_pos (show 1 ≤ n by omega)]
    simp only [show ¬ n = 0 by omega, show ¬ n = 1 by omega, show ¬ n = 2 by omega, show ¬ n = 3 by omega, show ¬ n = 4 by omega, show ¬ n = 5 by omega, show ¬ n = 6 by omega, show ¬ n = 7 by omega, show ¬ n = 8 by omega, if_false]
    omega
  · have val (k : ℕ) : a k = if k = 0 then 1 else count k := by
      cases k with
      | zero => rfl
      | succ k => simpa using formula k
    simp only [val]
    interval_cases n <;> norm_num [count,w]
