import OMAStatements.S_mo_141686
import Mathlib

namespace OMA.S_mo_141686.Expansion

def stepX (A : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  A ∪ A.image (fun p => (p.1 + 1,p.2))

def stepY (A : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  A ∪ A.image (fun p => (p.1,p.2 + 1))

private lemma stepX_growth (A : Finset (ℤ × ℤ)) :
    A.card + (A.image Prod.snd).card ≤ (stepX A).card := by
  let Y := A.image Prod.snd
  let I : Y → Finset ℤ := fun y => (A.filter fun p => p.2 = y.val).image Prod.fst
  have hI (y : Y) : (I y).Nonempty := by
    obtain ⟨⟨x,z⟩, hp, he⟩ := Finset.mem_image.mp y.property
    exact ⟨x, Finset.mem_image.mpr ⟨(x,z), Finset.mem_filter.mpr ⟨hp,he⟩,rfl⟩⟩
  let e : Y ↪ ℤ × ℤ := ⟨fun y => ((I y).max' (hI y) + 1, y.val),
    fun a b h => Subtype.ext (congrArg Prod.snd h)⟩
  let X := Finset.univ.map e
  have hsubA : A ⊆ stepX A := Finset.subset_union_left
  have hsubX : X ⊆ stepX A := by
    intro p hp
    obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨⟨x,z⟩, hq, hmax⟩ := Finset.mem_image.mp (Finset.max'_mem (I y) (hI y))
    obtain ⟨hq,hz⟩ := Finset.mem_filter.mp hq
    change z = y.val at hz
    change x = (I y).max' (hI y) at hmax
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(x,z),hq,by
      change (x+1,z) = ((I y).max' (hI y)+1,y.val)
      rw [hz,hmax]⟩
  have hdis : Disjoint A X := by
    apply Finset.disjoint_left.mpr
    intro p hp hX
    obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hX
    have hmem : (I y).max' (hI y) + 1 ∈ I y :=
      Finset.mem_image.mpr ⟨e y, Finset.mem_filter.mpr ⟨hp,rfl⟩,rfl⟩
    have hle := Finset.le_max' (I y) _ hmem
    omega
  calc
    _ = (A ∪ X).card := by rw [Finset.card_union_of_disjoint hdis]; simp [X, Finset.card_map, Fintype.card_coe,Y]
    _ ≤ _ := Finset.card_le_card (Finset.union_subset hsubA hsubX)

private lemma stepY_growth (A : Finset (ℤ × ℤ)) :
    A.card + (A.image Prod.fst).card ≤ (stepY A).card := by
  let e : (ℤ × ℤ) ↪ (ℤ × ℤ) := (Equiv.prodComm ℤ ℤ).toEmbedding
  have hm : stepX (A.map e) = (stepY A).map e := by
    simp only [stepX,stepY,Finset.map_eq_image,Finset.image_union,Finset.image_image]
    rfl
  have hr : (A.map e).image Prod.snd = A.image Prod.fst := by
    rw [Finset.map_eq_image,Finset.image_image]
    rfl
  simpa only [hm,hr,Finset.card_map] using stepX_growth (A.map e)

private lemma stepX_columns (A : Finset (ℤ × ℤ)) (hne : A.Nonempty) :
    (A.image Prod.fst).card + 1 ≤ ((stepX A).image Prod.fst).card := by
  let B := A.image Prod.fst
  have hb : B.Nonempty := hne.image _
  let x := B.max' hb
  have hx : x ∈ B := Finset.max'_mem _ _
  have hxnot : x + 1 ∉ B := by
    intro h
    have hh := Finset.le_max' B (x+1) h
    change x+1 ≤ x at hh
    omega
  have hin : insert (x+1) B ⊆ (stepX A).image Prod.fst := by
    intro t ht
    rcases Finset.mem_insert.mp ht with h | h
    · subst t
      obtain ⟨⟨a,b⟩,ha,he⟩ := Finset.mem_image.mp hx
      refine Finset.mem_image.mpr ⟨(a+1,b),Finset.mem_union_right _ ?_,by simp [show a=x from he]⟩
      exact Finset.mem_image.mpr ⟨(a,b),ha,rfl⟩
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨p,Finset.mem_union_left _ hp,rfl⟩
  simpa [Finset.card_insert_of_notMem hxnot,B] using Finset.card_le_card hin

lemma stepXY_growth : ∀ A : Finset (ℤ × ℤ), A.Nonempty →
    A.card + (A.image Prod.fst).card + (A.image Prod.snd).card + 1 ≤
      (stepY (stepX A)).card := by
  intro A h
  have hx := stepX_growth A
  have hy := stepY_growth (stepX A)
  have hz := stepX_columns A h
  omega


def planarNeighbor (T : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  T.biUnion fun p =>
    {(p.1+1,p.2),(p.1-1,p.2),(p.1,p.2+1),(p.1,p.2-1)}

def diagonalCode (c : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  ((p.1 + p.2 - c) / 2,(p.1 - p.2 - c) / 2)

def neighborCode (c : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  let q := diagonalCode (1-c) p
  (q.1+(1-c),q.2+(1-c))

private lemma diag_inj {c : ℤ} {p q : ℤ × ℤ}
    (hp : (p.1+p.2)%2 = c) (hq : (q.1+q.2)%2 = c)
    (h : diagonalCode c p = diagonalCode c q) : p = q := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  dsimp [diagonalCode] at h₁ h₂
  apply Prod.ext <;> omega

private lemma neighbor_lift {T : Finset (ℤ × ℤ)} {c : ℤ} {p : ℤ × ℤ}
    (hT : ∀ p ∈ T, (p.1+p.2)%2 = c) (hp : p ∈ T)
    (a b : ℤ) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    ((diagonalCode c p).1+a,(diagonalCode c p).2+b) ∈
      (planarNeighbor T).image (neighborCode c) := by
  let q := (if a=0 then (if b=0 then (p.1-1,p.2) else (p.1,p.2-1))
    else (if b=0 then (p.1,p.2+1) else (p.1+1,p.2)))
  refine Finset.mem_image.mpr ⟨q, Finset.mem_biUnion.mpr ⟨p,hp,?_⟩, ?_⟩
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [q]
  · have hc := hT p hp
    have h01 : c = 0 ∨ c = 1 := by omega
    rcases h01 with rfl | rfl <;>
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        apply Prod.ext <;>
          simp [q,neighborCode,diagonalCode] at * <;> omega

/-- Checkerboard neighborhood grows by at least r+s+1, with r*s ≥ |T|. -/
lemma planarGrowth (T : Finset (ℤ × ℤ)) (hT : T.Nonempty) (c : ℤ)
    (hpar : ∀ p ∈ T, (p.1+p.2)%2 = c) :
    ∃ r s : ℕ, T.card ≤ r*s ∧ T.card+r+s+1 ≤ (planarNeighbor T).card := by
  let A := T.image (diagonalCode c)
  have hcard : A.card = T.card :=
    Finset.card_image_of_injOn fun p hp q hq he => diag_inj (hpar p hp) (hpar q hq) he
  have hprod : A ⊆ (A.image Prod.fst) ×ˢ (A.image Prod.snd) := by
    intro p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp,Finset.mem_image_of_mem _ hp⟩
  refine ⟨(A.image Prod.fst).card,(A.image Prod.snd).card,?_,?_⟩
  · simpa only [Finset.card_product,hcard] using Finset.card_le_card hprod
  have hex : stepY (stepX A) ⊆ (planarNeighbor T).image (neighborCode c) := by
    have aux {u : ℤ × ℤ} (hu : u ∈ stepX A) (b : ℤ) (hb : b = 0 ∨ b = 1) :
        (u.1,u.2+b) ∈ (planarNeighbor T).image (neighborCode c) := by
      rcases Finset.mem_union.mp hu with hu | hu
      · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
        simpa using neighbor_lift hpar hp 0 b (Or.inl rfl) hb
      · obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hu
        obtain ⟨p,hp,hep⟩ := Finset.mem_image.mp (show w ∈ T.image (diagonalCode c) from hw)
        rw [← he, ← hep]
        simpa using neighbor_lift hpar hp 1 b (Or.inr rfl) hb
    intro u hu
    rcases Finset.mem_union.mp hu with hu | hu
    · simpa using aux hu 0 (Or.inl rfl)
    · obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hu
      rw [← he]
      exact aux hw 1 (Or.inr rfl)
  rw [← hcard]
  exact (stepXY_growth A (hT.image _)).trans
    ((Finset.card_le_card hex).trans Finset.card_image_le)



end OMA.S_mo_141686.Expansion



/-!
# Balanced independent sets in even rectangular and toroidal grids

Source: https://mathoverflow.net/questions/141686
Credit: @Venkat-RJ

Both optima are proved, including the toroidal upper bound by
cutting at a full checkerboard cross and estimating the planar neighborhood. On the
2m by 2n grid with 1 ≤ m ≤ n, the achieved size is 2mn minus twice the ceiling of
m/2 with open boundaries and 2mn minus 2m with periodic boundaries.

Boris Bukh's comment on the question describes a construction using opposite
checkerboard phases. For prior work on full alternating rows and columns and
on square-lattice isoperimetry, see the references in the accompanying proof notes.
-/
namespace OMA.S_mo_141686

private def rowBit (b : Bool) (j : ℕ) : ℕ :=
  if b then j % 2 else 1 - j % 2

private lemma rowBit_lt (b : Bool) (j : ℕ) : rowBit b j < 2 := by
  cases b <;> simp [rowBit] <;> omega

private def blockPoint (m n a h c w : ℕ) (ha : a+h ≤ m) (hc : c+w ≤ 2*n)
    (b : Bool) (q : Fin h × Fin w) : Grid m n :=
  (⟨2*(a+q.1.val)+rowBit b (c+q.2.val), by
    have H := q.1.isLt
    have H' := rowBit_lt b (c+q.2.val)
    omega⟩,
   ⟨c+q.2.val, by have H := q.2.isLt; omega⟩)

private lemma blockPoint_inj (m n a h c w : ℕ) (ha : a+h ≤ m) (hc : c+w ≤ 2*n)
    (b : Bool) : Function.Injective (blockPoint m n a h c w ha hc b) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ he
  have h₂ : c+j.val = c+j'.val := congrArg (fun p : Grid m n => p.2.val) he
  have hj : j = j' := Fin.ext (by omega)
  subst j'
  have h₁ : 2*(a+i.val)+rowBit b (c+j.val) = 2*(a+i'.val)+rowBit b (c+j.val) :=
    congrArg (fun p : Grid m n => p.1.val) he
  have hi : i = i' := Fin.ext (by omega)
  subst i'
  rfl

private def block (m n a h c w : ℕ) (ha : a+h ≤ m) (hc : c+w ≤ 2*n)
    (b : Bool) : Finset (Grid m n) :=
  Finset.univ.map ⟨blockPoint m n a h c w ha hc b, blockPoint_inj m n a h c w ha hc b⟩

private lemma card_block (m n a h c w : ℕ) (ha : a+h ≤ m) (hc : c+w ≤ 2*n)
    (b : Bool) : (block m n a h c w ha hc b).card = h*w := by
  simp [block]

private lemma block_info {m n a h c w : ℕ} {ha : a+h ≤ m} {hc : c+w ≤ 2*n}
    {b : Bool} {p : Grid m n} (hp : p ∈ block m n a h c w ha hc b) :
    a ≤ p.1.val/2 ∧ p.1.val/2 < a+h ∧ c ≤ p.2.val ∧ p.2.val < c+w ∧ parity p = b := by
  rw [block, Finset.mem_map] at hp
  obtain ⟨⟨i,j⟩,_,rfl⟩ := hp
  have hi := i.isLt
  have hj := j.isLt
  have hb := rowBit_lt b (c+j.val)
  have hrs : (2*(a+i.val)+rowBit b (c+j.val))/2 = a+i.val := by omega
  refine ⟨by change a ≤ (2*(a+i.val)+rowBit b (c+j.val))/2; omega, ?_, ?_, ?_, ?_⟩
  · change (2*(a+i.val)+rowBit b (c+j.val))/2 < a+h
    omega
  · change c ≤ c+j.val
    omega
  · change c+j.val < c+w
    omega
  · cases b
    · simp [parity, blockPoint, rowBit]
      omega
    · simp [parity, blockPoint, rowBit]

private lemma countColor_union_const {m n : ℕ} (s t : Finset (Grid m n))
    (hs : ∀ x ∈ s, parity x = true) (ht : ∀ x ∈ t, parity x = false) :
    countColor (s ∪ t) true = s.card ∧ countColor (s ∪ t) false = t.card := by
  constructor
  · unfold countColor
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hx | hx, hc⟩
      · exact hx
      · simp [ht x hx] at hc
    · intro hx
      exact ⟨Or.inl hx,hs x hx⟩
  · unfold countColor
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hx | hx, hc⟩
      · simp [hs x hx] at hc
      · exact hx
    · intro hx
      exact ⟨Or.inr hx,ht x hx⟩

private lemma disjoint_of_color {m n : ℕ} (s t : Finset (Grid m n))
    (hs : ∀ x ∈ s, parity x = true) (ht : ∀ x ∈ t, parity x = false) :
    Disjoint s t := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have h := (hs x hx).symm.trans (ht x hy)
  contradiction

private lemma adj_cases {m n : ℕ} {p q : Grid m n} (h : adjacent p q) :
    (p.2.val = q.2.val ∧ (p.1.val+1 = q.1.val ∨ q.1.val+1 = p.1.val)) ∨
    (p.1.val = q.1.val ∧ (p.2.val+1 = q.2.val ∨ q.2.val+1 = p.2.val)) := by
  unfold adjacent at h
  omega

private lemma adj_ne_color {m n : ℕ} {p q : Grid m n} (h : adjacent p q) :
    parity p ≠ parity q := by
  obtain ⟨h₂,h₁⟩ | ⟨h₁,h₂⟩ := adj_cases h <;> simp only [parity, ne_eq, decide_eq_decide] <;> omega

private lemma open_cross {m n : ℕ} (hn : 0 < n) {p q : Grid m n}
    (hp : p.2.val < n) (hq : n ≤ q.2.val) (h : adjacent p q) :
    p.1.val = q.1.val ∧ p.2.val = n-1 ∧ q.2.val = n := by
  rcases adj_cases h with ⟨h₂,_⟩ | ⟨h₁,h₂⟩
  · omega
  · omega

/-- Attainment of the asserted open-boundary optimum in the ordering m ≤ n. -/
lemma open_attains_ordered (m n : ℕ) (hn : 0 < n) :
    2*(m*(n-1)+m/2) ∈ attainable m n := by
  let A := block m n 0 m 0 (n-1) (by omega) (by omega) true
  let B := block m n 0 (m/2) (n-1) 1 (by omega) (by omega) true
  let C := block m n 0 m (n+1) (n-1) (by omega) (by omega) false
  let D := block m n (m/2) (m/2) n 1 (by omega) (by omega) false
  let s := A ∪ B
  let t := C ∪ D
  have hA {x} (hx : x ∈ A) := block_info hx
  have hB {x} (hx : x ∈ B) := block_info hx
  have hC {x} (hx : x ∈ C) := block_info hx
  have hD {x} (hx : x ∈ D) := block_info hx
  have hs : ∀ x ∈ s, parity x = true := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (hA hx).2.2.2.2
    · exact (hB hx).2.2.2.2
  have ht : ∀ x ∈ t, parity x = false := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (hC hx).2.2.2.2
    · exact (hD hx).2.2.2.2
  have hscols : ∀ p ∈ s, p.2.val < n := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · have H := (hA hp).2.2.2.1
      omega
    · have H := (hB hp).2.2.2.1
      omega
  have htcols : ∀ q ∈ t, n ≤ q.2.val := by
    intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · have H := (hC hq).2.2.1
      omega
    · exact (hD hq).2.2.1
  have hcross : ∀ p ∈ s, ∀ q ∈ t, ¬ adjacent p q := by
    intro p hp q hq ha
    obtain ⟨hr,hpc,hqc⟩ := open_cross hn (hscols p hp) (htcols q hq) ha
    rcases Finset.mem_union.mp hp with hp | hp
    · have H := (hA hp).2.2.2.1
      omega
    · rcases Finset.mem_union.mp hq with hq | hq
      · have H := (hC hq).2.2.1
        omega
      · have H := (hB hp).2.1
        have I := (hD hq).1
        omega
  have hAB : Disjoint A B := Finset.disjoint_left.mpr (by
    intro p hp hq
    have H := (hA hp).2.2.2.1
    have I := (hB hq).2.2.1
    omega)
  have hCD : Disjoint C D := Finset.disjoint_left.mpr (by
    intro p hp hq
    have H := (hC hp).2.2.1
    have I := (hD hq).2.2.2.1
    omega)
  have hsc : s.card = m*(n-1)+m/2 := by
    change (A ∪ B).card = _
    rw [Finset.card_union_of_disjoint hAB]
    simp [A, B, card_block]
  have htc : t.card = m*(n-1)+m/2 := by
    change (C ∪ D).card = _
    rw [Finset.card_union_of_disjoint hCD]
    simp [C, D, card_block]
  refine ⟨s ∪ t, ?_, ?_, ?_⟩
  · intro x hx y hy ha
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact adj_ne_color ha ((hs x hx).trans (hs y hy).symm)
    · exact hcross x hx y hy ha
    · exact hcross y hy x hx (by unfold adjacent at *; omega)
    · exact adj_ne_color ha ((ht x hx).trans (ht y hy).symm)
  · obtain ⟨h₁,h₂⟩ := countColor_union_const s t hs ht
    unfold balanced
    rw [h₁,h₂,hsc,htc]
  · rw [Finset.card_union_of_disjoint (disjoint_of_color s t hs ht),hsc,htc]
    omega

private lemma val_next {k : ℕ} (i : Fin (2*k)) :
    (next (k:=k) i).val = (i.val+1) % (2*k) := by
  simp [next, finRotate_apply, Fin.val_add]

private lemma next_mod_two {k : ℕ} (i : Fin (2*k)) :
    (next (k:=k) i).val % 2 = (i.val+1) % 2 := by
  rw [val_next, Nat.mod_mod_of_dvd _ (by omega)]

private lemma tor_row_ne_color {m n : ℕ} (p : Grid m n) :
    parity (m:=m) (n:=n) (next p.1,p.2) ≠ parity p := by
  simp only [parity, ne_eq, decide_eq_decide]
  rw [next_mod_two]
  omega

private lemma tor_col_ne_color {m n : ℕ} (p : Grid m n) :
    parity (m:=m) (n:=n) (p.1,next p.2) ≠ parity p := by
  simp only [parity, ne_eq, decide_eq_decide]
  rw [next_mod_two]
  omega

/-- Attainment of the asserted toroidal optimum in the ordering m ≤ n. -/
lemma tor_attains_ordered (m n : ℕ) (hn : 0 < n) :
    2*m*(n-1) ∈ torAttainable m n := by
  let s := block m n 0 m 0 (n-1) (by omega) (by omega) true
  let t := block m n 0 m n (n-1) (by omega) (by omega) false
  have hs (p) (hp : p ∈ s) : parity p = true := (block_info hp).2.2.2.2
  have ht (p) (hp : p ∈ t) : parity p = false := (block_info hp).2.2.2.2
  have hsc : s.card = m*(n-1) := card_block .. 
  have htc : t.card = m*(n-1) := card_block ..
  have hsl (p) (hp : p ∈ s) : p.2.val < n-1 := by
    have H := (block_info hp).2.2.2.1
    omega
  have htl (p) (hp : p ∈ t) : n ≤ p.2.val ∧ p.2.val < 2*n-1 := by
    have H := (block_info hp).2.2.1
    have I := (block_info hp).2.2.2.1
    omega
  refine ⟨s ∪ t, ?_, ?_, ?_⟩
  · intro p hp
    constructor
    · intro h
      rcases Finset.mem_union.mp hp with hp | hp <;> rcases Finset.mem_union.mp h with h | h
      · exact tor_row_ne_color p ((hs _ h).trans (hs _ hp).symm)
      · have H := hsl _ hp
        have I := (htl _ h).1
        change n ≤ p.2.val at I
        omega
      · have H := (htl _ hp).1
        have I := hsl _ h
        change p.2.val < n-1 at I
        omega
      · exact tor_row_ne_color p ((ht _ h).trans (ht _ hp).symm)
    · intro h
      rcases Finset.mem_union.mp hp with hp | hp <;> rcases Finset.mem_union.mp h with h | h
      · exact tor_col_ne_color p ((hs _ h).trans (hs _ hp).symm)
      · have H := hsl _ hp
        have I := (htl _ h).1
        change n ≤ (next p.2).val at I
        rw [val_next, Nat.mod_eq_of_lt (by omega)] at I
        omega
      · have H := (htl _ hp).2
        have H' := (htl _ hp).1
        have I := hsl _ h
        change (next p.2).val < n-1 at I
        rw [val_next, Nat.mod_eq_of_lt (by omega)] at I
        omega
      · exact tor_col_ne_color p ((ht _ h).trans (ht _ hp).symm)
  · obtain ⟨h₁,h₂⟩ := countColor_union_const s t hs ht
    unfold balanced
    rw [h₁,h₂,hsc,htc]
  · rw [Finset.card_union_of_disjoint (disjoint_of_color s t hs ht),hsc,htc]
    rw [Nat.mul_assoc]
    exact (Nat.two_mul _).symm


private def transpose {m n : ℕ} : Grid m n ≃ Grid n m := Equiv.prodComm _ _

private lemma parity_transpose {m n : ℕ} (p : Grid m n) :
    parity (transpose p) = parity p := by
  simp only [parity, decide_eq_decide]
  exact eq_comm

private lemma transpose_independent {m n : ℕ} (s : Finset (Grid m n))
    (h : independent s) : independent (s.map transpose.toEmbedding) := by
  intro p hp q hq hAdj
  obtain ⟨x,hx,he⟩ := Finset.mem_map.mp hp
  obtain ⟨y,hy,he'⟩ := Finset.mem_map.mp hq
  subst p
  subst q
  apply h x hx y hy
  have H : adjacent (m:=n) (n:=m) (x.2,x.1) (y.2,y.1) := hAdj
  unfold adjacent at H ⊢
  dsimp only at H
  omega

private lemma transpose_torIndependent {m n : ℕ} (s : Finset (Grid m n))
    (h : torIndependent s) : torIndependent (s.map transpose.toEmbedding) := by
  intro p hp
  obtain ⟨x,hx,he⟩ := Finset.mem_map.mp hp
  subst p
  constructor <;> intro hp
  · obtain ⟨y,hy,he⟩ := Finset.mem_map.mp hp
    apply (h x hx).2
    have H : transpose y = transpose (x.1,next x.2) := he
    exact (transpose.injective H) ▸ hy
  · obtain ⟨y,hy,he⟩ := Finset.mem_map.mp hp
    apply (h x hx).1
    have H : transpose y = transpose (next x.1,x.2) := he
    exact (transpose.injective H) ▸ hy

private lemma transpose_balanced {m n : ℕ} (s : Finset (Grid m n))
    (h : balanced s) : balanced (s.map transpose.toEmbedding) := by
  have H (b : Bool) : (s.map transpose.toEmbedding).filter (fun x => parity x = b) =
      (s.filter (fun x => parity x = b)).map transpose.toEmbedding := by
    ext p
    constructor
    · intro hp
      obtain ⟨hm,hc⟩ := Finset.mem_filter.mp hp
      obtain ⟨q,hq,he⟩ := Finset.mem_map.mp hm
      refine Finset.mem_map.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,?_⟩,he⟩
      rw [← parity_transpose q]
      exact he ▸ hc
    · intro hp
      obtain ⟨q,hq,he⟩ := Finset.mem_map.mp hp
      obtain ⟨hm,hc⟩ := Finset.mem_filter.mp hq
      refine Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨q,hm,he⟩,?_⟩
      rw [← he]
      exact (parity_transpose q).trans hc
  unfold balanced countColor at *
  rw [H true,H false,Finset.card_map,Finset.card_map]
  exact h

/-- This proves attainment of both bounds, but not that they are greatest. -/
lemma attainable_bounds (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (2*(min m n*(max m n-1)+min m n/2)) ∈ attainable m n ∧
    (2*min m n*(max m n-1)) ∈ torAttainable m n := by
  rcases le_total m n with h | h
  · simpa only [min_eq_left h,max_eq_right h] using
      And.intro (open_attains_ordered m n hn) (tor_attains_ordered m n hn)
  · simp only [min_eq_right h,max_eq_left h]
    constructor
    · obtain ⟨s,hi,hb,hc⟩ := open_attains_ordered n m hm
      exact ⟨s.map transpose.toEmbedding,transpose_independent s hi,transpose_balanced s hb,
        by simpa only [Finset.card_map] using hc⟩
    · obtain ⟨s,hi,hb,hc⟩ := tor_attains_ordered n m hm
      exact ⟨s.map transpose.toEmbedding,transpose_torIndependent s hi,
        transpose_balanced s hb,by simpa only [Finset.card_map] using hc⟩


open Finset

private def coarse {m n : ℕ} (p : Grid m n) : Fin m × Fin n :=
  (⟨p.1.val/2, by have H := p.1.isLt; omega⟩,
   ⟨p.2.val/2, by have H := p.2.isLt; omega⟩)

private def bv {m n : ℕ} (p : Fin m × Fin n) (i j : Fin 2) : Grid m n :=
  (⟨2*p.1.val+i.val, by have H := p.1.isLt; have H' := i.isLt; omega⟩,
   ⟨2*p.2.val+j.val, by have H := p.2.isLt; have H' := j.isLt; omega⟩)

private lemma coarse_bv {m n : ℕ} (p : Fin m × Fin n) (i j : Fin 2) :
    coarse (bv p i j) = p := by
  apply Prod.ext <;> apply Fin.ext
  · change (2*p.1.val+i.val)/2 = _
    have H := i.isLt
    omega
  · change (2*p.2.val+j.val)/2 = _
    have H := j.isLt
    omega

private def fiber {m n : ℕ} (s : Finset (Grid m n)) (p : Fin m × Fin n) :=
  s.filter (fun x => coarse x = p)

private lemma mem_fiber {m n : ℕ} {s : Finset (Grid m n)} {p : Fin m × Fin n}
    {x : Grid m n} : x ∈ fiber s p ↔ x ∈ s ∧ coarse x = p := Finset.mem_filter

private lemma fiber_shift {m n : ℕ} {p : Fin m × Fin n} {x : Grid m n}
    (hx : coarse x = p) :
    ∃ i j : Fin 2, bv p i j = x := by
  subst p
  refine ⟨⟨x.1.val % 2, by omega⟩, ⟨x.2.val % 2, by omega⟩, ?_⟩
  apply Prod.ext <;> apply Fin.ext
  · change 2*(x.1.val/2)+x.1.val%2 = x.1.val
    omega
  · change 2*(x.2.val/2)+x.2.val%2 = x.2.val
    omega

private lemma eq_or_local_adj_of_column {m n : ℕ} {p : Fin m × Fin n} {x y : Grid m n}
    (hx : coarse x = p) (hy : coarse y = p) (hj : x.2.val = y.2.val) :
    x = y ∨ adjacent x y := by
  have H : x.1.val/2 = y.1.val/2 := congrArg (fun z : Fin m × Fin n => z.1.val) (hx.trans hy.symm)
  by_cases hi : x.1.val = y.1.val
  · exact Or.inl (Prod.ext (Fin.ext hi) (Fin.ext hj))
  · right
    unfold adjacent
    omega

private def localColumn {m n : ℕ} (x : Grid m n) : Fin 2 :=
  ⟨x.2.val%2, by omega⟩

private lemma localColumn_injOn {m n : ℕ} {s : Finset (Grid m n)} (h : independent s)
    (p : Fin m × Fin n) : Set.InjOn localColumn (fiber s p : Set (Grid m n)) := by
  intro x hx y hy hxy
  obtain ⟨hxs,hxp⟩ := mem_fiber.mp hx
  obtain ⟨hys,hyp⟩ := mem_fiber.mp hy
  have H : x.2.val/2 = y.2.val/2 := congrArg (fun z : Fin m × Fin n => z.2.val) (hxp.trans hyp.symm)
  have H' : x.2.val%2 = y.2.val%2 := congrArg Fin.val hxy
  exact (eq_or_local_adj_of_column hxp hyp (by omega)).resolve_right (h x hxs y hys)

private lemma fiber_card_le {m n : ℕ} {s : Finset (Grid m n)} (h : independent s)
    (p : Fin m × Fin n) : (fiber s p).card ≤ 2 := by
  have H := card_le_card_of_injOn localColumn (s:=fiber s p) (t:=Finset.univ)
    (fun _ _ => mem_univ _) (localColumn_injOn h p)
  simpa using H

private lemma same_color_in_fiber {m n : ℕ} {s : Finset (Grid m n)} (h : independent s)
    {p : Fin m × Fin n} {x y : Grid m n} (hx : x ∈ fiber s p) (hy : y ∈ fiber s p) :
    parity x = parity y := by
  obtain ⟨hxs,hxp⟩ := mem_fiber.mp hx
  obtain ⟨hys,hyp⟩ := mem_fiber.mp hy
  have H₁ : x.1.val/2 = y.1.val/2 := congrArg (fun z : Fin m × Fin n => z.1.val) (hxp.trans hyp.symm)
  have H₂ : x.2.val/2 = y.2.val/2 := congrArg (fun z : Fin m × Fin n => z.2.val) (hxp.trans hyp.symm)
  have H₃ := h x hxs y hys
  unfold adjacent at H₃
  simp only [parity, decide_eq_decide]
  omega

private lemma full_column {m n : ℕ} {s : Finset (Grid m n)} (h : independent s)
    {p : Fin m × Fin n} (hc : (fiber s p).card = 2) (j : Fin 2) :
    ∃ x ∈ fiber s p, localColumn x = j := by
  have hh : (univ : Finset (Fin 2)).card ≤ (fiber s p).card := by simp [hc]
  exact surjOn_of_injOn_of_card_le localColumn
    (fun _ _ => mem_univ _) (localColumn_injOn h p) hh (mem_univ j)

private def badBlocks {m n : ℕ} (s : Finset (Grid m n)) : Finset (Fin m × Fin n) :=
  Finset.univ.filter (fun p => (fiber s p).card < 2)

private lemma badBlocks_le_deficit {m n : ℕ} {s : Finset (Grid m n)} (hi : independent s) :
    (badBlocks s).card + s.card ≤ 2*(m*n) := by
  have H : s.card = ∑ p : Fin m × Fin n, (fiber s p).card :=
    card_eq_sum_card_fiberwise (f:=coarse) (fun _ _ => mem_univ _)
  have Hb : (badBlocks s).card =
      ∑ p : Fin m × Fin n, if (fiber s p).card < 2 then 1 else 0 := by
    simp [badBlocks, Finset.sum_ite]
  rw [H,Hb,← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ _p : Fin m × Fin n, (2 : ℕ) := by
      apply Finset.sum_le_sum
      intro p _
      have H := fiber_card_le hi p
      split <;> omega
    _ = _ := by simp [Nat.mul_comm]

private lemma card_balance_even {m n : ℕ} {s : Finset (Grid m n)} (h : balanced s) :
    s.card = 2*countColor s true := by
  have H : (s.filter (fun x => parity x = true)).card +
      (s.filter (fun x => parity x = false)).card = s.card := by
    rw [← Finset.card_union_of_disjoint (by
       apply Finset.disjoint_left.mpr
       intro x h₁ h₂
       have H₁ := (Finset.mem_filter.mp h₁).2
       have H₂ := (Finset.mem_filter.mp h₂).2
       simp [H₁] at H₂)]
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    cases parity x <;> simp
  unfold balanced countColor at h
  unfold countColor
  omega



private def phase {m n : ℕ} (s : Finset (Grid m n)) (p : Fin m × Fin n) : Bool :=
  decide (((fiber s p).filter (fun x => parity x = true)).Nonempty)

private lemma phase_eq {m n : ℕ} {s : Finset (Grid m n)} (hi : independent s)
    {p : Fin m × Fin n} {x : Grid m n} (hx : x ∈ fiber s p) :
    phase s p = parity x := by
  cases hb : parity x
  · simp only [phase, decide_eq_false_iff_not]
    rintro ⟨y,hy⟩
    obtain ⟨hy,hyb⟩ := mem_filter.mp hy
    have hc := same_color_in_fiber hi hy hx
    simp [hyb,hb] at hc
  · exact decide_eq_true ⟨x,mem_filter.mpr ⟨hx,hb⟩⟩

private def localRow {m n : ℕ} (x : Grid m n) : Fin 2 := ⟨x.1.val%2,by omega⟩

private lemma full_row {m n : ℕ} {s : Finset (Grid m n)} (h : independent s)
    {p : Fin m × Fin n} (hc : (fiber s p).card = 2) (j : Fin 2) :
    ∃ x ∈ fiber s p, localRow x = j := by
  obtain ⟨x,hx,hxj⟩ := full_column h hc 0
  obtain ⟨y,hy,hyj⟩ := full_column h hc 1
  have h₁ : x.2.val % 2 = 0 := congrArg Fin.val hxj
  have h₂ : y.2.val % 2 = 1 := congrArg Fin.val hyj
  have hc := same_color_in_fiber h hx hy
  simp only [parity,decide_eq_decide] at hc
  by_cases he : x.1.val%2 = j.val
  · exact ⟨x,hx,Fin.ext he⟩
  · refine ⟨y,hy,Fin.ext ?_⟩
    change y.1.val%2 = j.val
    have H := j.isLt
    omega

private lemma phase_horizontal {m n : ℕ} {s : Finset (Grid m n)} (hi : independent s)
    {a : Fin m} {b c : Fin n} (hbc : b.val+1 = c.val)
    (hb : (fiber s (a,b)).card = 2) (hc : (fiber s (a,c)).card = 2) :
    phase s (a,b) = phase s (a,c) := by
  obtain ⟨x,hx,hxc⟩ := full_column hi hb 1
  obtain ⟨y,hy,hyc⟩ := full_column hi hc 0
  have h₁ : x.2.val%2 = 1 := congrArg Fin.val hxc
  have h₂ : y.2.val%2 = 0 := congrArg Fin.val hyc
  obtain ⟨hxs,hxp⟩ := mem_fiber.mp hx
  obtain ⟨hys,hyp⟩ := mem_fiber.mp hy
  have h₃ : x.2.val/2 = b.val := congrArg (fun z : Fin m × Fin n => z.2.val) hxp
  have h₄ : y.2.val/2 = c.val := congrArg (fun z : Fin m × Fin n => z.2.val) hyp
  have h₅ : x.1.val/2 = y.1.val/2 := by
    have H : x.1.val/2 = a.val := congrArg (fun z : Fin m × Fin n => z.1.val) hxp
    have H' : y.1.val/2 = a.val := congrArg (fun z : Fin m × Fin n => z.1.val) hyp
    omega
  rw [phase_eq hi hx,phase_eq hi hy]
  have H := hi x hxs y hys
  unfold adjacent at H
  simp only [parity,decide_eq_decide]
  omega

private lemma phase_vertical {m n : ℕ} {s : Finset (Grid m n)} (hi : independent s)
    {a b : Fin m} {c : Fin n} (hab : a.val+1 = b.val)
    (ha : (fiber s (a,c)).card = 2) (hb : (fiber s (b,c)).card = 2) :
    phase s (a,c) = phase s (b,c) := by
  obtain ⟨x,hx,hxc⟩ := full_row hi ha 1
  obtain ⟨y,hy,hyc⟩ := full_row hi hb 0
  have h₁ : x.1.val%2 = 1 := congrArg Fin.val hxc
  have h₂ : y.1.val%2 = 0 := congrArg Fin.val hyc
  obtain ⟨hxs,hxp⟩ := mem_fiber.mp hx
  obtain ⟨hys,hyp⟩ := mem_fiber.mp hy
  have h₃ : x.1.val/2 = a.val := congrArg (fun z : Fin m × Fin n => z.1.val) hxp
  have h₄ : y.1.val/2 = b.val := congrArg (fun z : Fin m × Fin n => z.1.val) hyp
  have h₅ : x.2.val/2 = y.2.val/2 := by
    have H : x.2.val/2 = c.val := congrArg (fun z : Fin m × Fin n => z.2.val) hxp
    have H' : y.2.val/2 = c.val := congrArg (fun z : Fin m × Fin n => z.2.val) hyp
    omega
  rw [phase_eq hi hx,phase_eq hi hy]
  have H := hi x hxs y hys
  unfold adjacent at H
  simp only [parity,decide_eq_decide]
  omega

private lemma interval_const {N : ℕ} (f : Fin N → Bool) (g : Fin N → Prop)
    (hn : ∀ x y, x.val+1 = y.val → g x → g y → f x = f y)
    (x y : Fin N) (hxy : x.val ≤ y.val)
    (h : ∀ z : Fin N, x.val ≤ z.val → z.val ≤ y.val → g z) : f x = f y := by
  have aux : ∀ (d : ℕ) (u : Fin N), u.val-x.val = d → x.val ≤ u.val →
      (∀ z : Fin N, x.val ≤ z.val → z.val ≤ u.val → g z) → f x = f u := by
    intro d
    induction d with
    | zero =>
      intro u hd hlu h
      have He : x = u := Fin.ext (by omega)
      exact congrArg f He
    | succ d ih =>
      intro u hd hlu h
      let z : Fin N := ⟨u.val-1,by have H := u.isLt; omega⟩
      have hz : z.val+1 = u.val := by change u.val-1+1 = u.val; omega
      have h₁ : x.val ≤ z.val := by omega
      have h₂ : z.val ≤ u.val := by omega
      exact (ih z (by omega) h₁ (fun w h₃ h₄ => h w h₃ (h₄.trans h₂))).trans
        (hn z u hz (h z h₁ h₂) (h u hlu le_rfl))
  exact aux _ y rfl hxy h


private def between {N : ℕ} (x z y : Fin N) : Prop :=
  (x.val < z.val ∧ z.val < y.val) ∨ (y.val < z.val ∧ z.val < x.val)

private lemma interval_witness {N : ℕ} (f : Fin N → Bool) (g : Fin N → Prop)
    (hn : ∀ x y, x.val+1 = y.val → g x → g y → f x = f y)
    (x y : Fin N) (hx : g x) (hy : g y) (hneq : f x ≠ f y) :
    ∃ z, between x z y ∧ ¬ g z := by
  by_contra hc
  push Not at hc
  have H {u v : Fin N} (huv : u.val ≤ v.val)
      (hends : (u = x ∧ v = y) ∨ (u = y ∧ v = x)) :
      ∀ z : Fin N, u.val ≤ z.val → z.val ≤ v.val → g z := by
    intro z hz₁ hz₂
    by_cases hzu : z = u
    · rcases hends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> subst z <;> assumption
    by_cases hzv : z = v
    · rcases hends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> subst z <;> assumption
    apply hc z
    have H₁ : z.val ≠ u.val := fun he => hzu (Fin.ext he)
    have H₂ : z.val ≠ v.val := fun he => hzv (Fin.ext he)
    rcases hends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨by omega,by omega⟩
    · exact Or.inr ⟨by omega,by omega⟩
  rcases le_total x.val y.val with hxy | hyx
  · exact hneq (interval_const f g hn x y hxy (H hxy (Or.inl ⟨rfl,rfl⟩)))
  · exact hneq (interval_const f g hn y x hyx (H hyx (Or.inr ⟨rfl,rfl⟩))).symm



private lemma clean_cross {m n : ℕ} {s : Finset (Grid m n)} (hi : independent s)
    (hm : (badBlocks s).card < m) (hn : (badBlocks s).card < n) :
    ∃ r : Fin m, ∃ c : Fin n,
      (∀ i, (fiber s (i,c)).card = 2 ∧ phase s (i,c) = phase s (r,c)) ∧
      (∀ j, (fiber s (r,j)).card = 2 ∧ phase s (r,j) = phase s (r,c)) := by
  have H₁ : ∃ r : Fin m, r ∉ (badBlocks s).image Prod.fst := by
    by_contra H
    push Not at H
    have H' := card_le_card (s:=(univ : Finset (Fin m)))
      (t:=(badBlocks s).image Prod.fst) (fun x _ => H x)
    simp only [card_univ,Fintype.card_fin] at H'
    exact (not_le_of_gt hm) (H'.trans card_image_le)
  have H₂ : ∃ c : Fin n, c ∉ (badBlocks s).image Prod.snd := by
    by_contra H
    push Not at H
    have H' := card_le_card (s:=(univ : Finset (Fin n)))
      (t:=(badBlocks s).image Prod.snd) (fun x _ => H x)
    simp only [card_univ,Fintype.card_fin] at H'
    exact (not_le_of_gt hn) (H'.trans card_image_le)
  obtain ⟨r,hr⟩ := H₁
  obtain ⟨c,hc⟩ := H₂
  have ar (j : Fin n) : (fiber s (r,j)).card = 2 := by
    have H := fiber_card_le hi (r,j)
    by_contra H'
    exact hr (mem_image_of_mem Prod.fst (s:=badBlocks s) (a:=(r,j))
      (mem_filter.mpr ⟨mem_univ _,by omega⟩))
  have ac (i : Fin m) : (fiber s (i,c)).card = 2 := by
    have H := fiber_card_le hi (i,c)
    by_contra H'
    exact hc (mem_image_of_mem Prod.snd (s:=badBlocks s) (a:=(i,c))
      (mem_filter.mpr ⟨mem_univ _,by omega⟩))
  refine ⟨r,c,fun i => ⟨ac i,?_⟩,fun j => ⟨ar j,?_⟩⟩
  · rcases le_total i.val r.val with h | h
    · exact interval_const (fun a => phase s (a,c)) (fun a => (fiber s (a,c)).card = 2)
        (fun _ _ h => phase_vertical hi h) i r h (fun z _ _ => ac z)
    · exact (interval_const (fun a => phase s (a,c)) (fun a => (fiber s (a,c)).card = 2)
        (fun _ _ h => phase_vertical hi h) r i h (fun z _ _ => ac z)).symm
  · rcases le_total j.val c.val with h | h
    · exact interval_const (fun a => phase s (r,a)) (fun a => (fiber s (r,a)).card = 2)
        (fun _ _ h => phase_horizontal hi h) j c h (fun z _ _ => ar z)
    · exact (interval_const (fun a => phase s (r,a)) (fun a => (fiber s (r,a)).card = 2)
        (fun _ _ h => phase_horizontal hi h) c j h (fun z _ _ => ar z)).symm

private def oppositeGood {m n : ℕ} (s : Finset (Grid m n)) (b : Bool) : Finset (Fin m × Fin n) :=
  univ.filter (fun p => (fiber s p).card = 2 ∧ phase s p ≠ b)

private lemma opp_good_count {m n : ℕ} {s : Finset (Grid m n)} (hi : independent s)
    {r : Fin m} {c : Fin n}
    (hcol : ∀ i, (fiber s (i,c)).card = 2 ∧ phase s (i,c) = phase s (r,c))
    (hrow : ∀ j, (fiber s (r,j)).card = 2 ∧ phase s (r,j) = phase s (r,c)) :
    2*(oppositeGood s (phase s (r,c))).card ≤
      (badBlocks s).card * (badBlocks s).card - (badBlocks s).card := by
  classical
  let B := badBlocks s
  let O := oppositeGood s (phase s (r,c))
  have hrw (p : O) : ∃ z : Fin n, between c z p.val.2 ∧ (p.val.1,z) ∈ B := by
    obtain ⟨hp,hpb⟩ := (mem_filter.mp p.prop).2
    obtain ⟨z,hz,hz'⟩ := interval_witness (fun j => phase s (p.val.1,j))
        (fun j => (fiber s (p.val.1,j)).card = 2) (fun _ _ h => phase_horizontal hi h)
        c p.val.2 (hcol p.val.1).1 hp
        (fun h => hpb (h.symm.trans (hcol p.val.1).2))
    exact ⟨z,hz,mem_filter.mpr ⟨mem_univ _,by have H := fiber_card_le hi (p.val.1,z); omega⟩⟩
  have hcw (p : O) : ∃ z : Fin m, between r z p.val.1 ∧ (z,p.val.2) ∈ B := by
    obtain ⟨hp,hpb⟩ := (mem_filter.mp p.prop).2
    obtain ⟨z,hz,hz'⟩ := interval_witness (fun i => phase s (i,p.val.2))
        (fun i => (fiber s (i,p.val.2)).card = 2) (fun _ _ h => phase_vertical hi h)
        r p.val.1 (hrow p.val.2).1 hp
        (fun h => hpb (h.symm.trans (hrow p.val.2).2))
    exact ⟨z,hz,mem_filter.mpr ⟨mem_univ _,by have H := fiber_card_le hi (z,p.val.2); omega⟩⟩
  let rwit (p : O) := (p.val.1,Classical.choose (hrw p))
  let cwit (p : O) := (Classical.choose (hcw p),p.val.2)
  have hR (p : O) : between c (rwit p).2 p.val.2 ∧ rwit p ∈ B := Classical.choose_spec (hrw p)
  have hC (p : O) : between r (cwit p).1 p.val.1 ∧ cwit p ∈ B := Classical.choose_spec (hcw p)
  have hswap (p q : O) (h₁ : rwit p = cwit q) (h₂ : cwit p = rwit q) : False := by
    have H₁ : (rwit p).2.val = q.val.2.val := by
      have H := congrArg (fun xy : Fin m × Fin n => xy.2.val) h₁
      exact H
    have H₂ : (rwit q).2.val = p.val.2.val := by
      have H := congrArg (fun xy : Fin m × Fin n => xy.2.val) h₂.symm
      exact H
    have H₃ := (hR p).1
    have H₄ := (hR q).1
    unfold between at H₃ H₄
    omega
  have heq (p q : O) (h₁ : rwit p = rwit q) (h₂ : cwit p = cwit q) : p = q := by
    apply Subtype.ext
    have H₁ := congrArg Prod.fst h₁
    have H₂ := congrArg Prod.snd h₂
    exact Prod.ext H₁ H₂
  let f (p : O × Bool) := if p.2 then (rwit p.1,cwit p.1) else (cwit p.1,rwit p.1)
  have hmap (p : O × Bool) : f p ∈ B.offDiag := by
    obtain ⟨p,b⟩ := p
    have hd : rwit p ≠ cwit p := fun he => hswap p p he he.symm
    cases b
    · exact mem_offDiag.mpr ⟨(hC p).2,(hR p).2,hd.symm⟩
    · exact mem_offDiag.mpr ⟨(hR p).2,(hC p).2,hd⟩
  have hinj : Function.Injective f := by
    rintro ⟨p,a⟩ ⟨q,b⟩ h
    cases a <;> cases b
    · have H : (cwit p,rwit p) = (cwit q,rwit q) := h
      exact congrArg (fun p : O => (p,false)) (heq p q (congrArg Prod.snd H) (congrArg Prod.fst H))
    · have H : (cwit p,rwit p) = (rwit q,cwit q) := h
      exact (hswap p q (congrArg Prod.snd H) (congrArg Prod.fst H)).elim
    · have H : (rwit p,cwit p) = (cwit q,rwit q) := h
      exact (hswap p q (congrArg Prod.fst H) (congrArg Prod.snd H)).elim
    · have H : (rwit p,cwit p) = (rwit q,cwit q) := h
      exact congrArg (fun p : O => (p,true)) (heq p q (congrArg Prod.fst H) (congrArg Prod.snd H))
  have H := card_le_card_of_injOn f (s:=univ) (t:=B.offDiag) (fun p _ => hmap p) hinj.injOn
  simpa [Finset.offDiag_card,Nat.mul_comm,O,B] using H

private lemma countColor_le_bad_good {m n : ℕ} {s : Finset (Grid m n)}
    (hi : independent s) (b : Bool) :
    countColor s (!b) ≤ (badBlocks s).card + 2*(oppositeGood s b).card := by
  let t := s.filter (fun x => parity x = !b)
  let B := badBlocks s
  let O := oppositeGood s b
  have H : countColor s (!b) = ∑ p : Fin m × Fin n, (fiber t p).card :=
    card_eq_sum_card_fiberwise (f:=coarse) (fun _ _ => mem_univ _)
  have Hb : B.card = ∑ p : Fin m × Fin n, if p ∈ B then 1 else 0 := by simp
  have Ho : O.card = ∑ p : Fin m × Fin n, if p ∈ O then 1 else 0 := by simp
  change countColor s (!b) ≤ B.card + 2*O.card
  rw [H,Hb,Ho,Nat.two_mul,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro p _
  have Hsub : fiber t p ⊆ fiber s p := by
    intro x hx
    obtain ⟨hx,hp⟩ := mem_fiber.mp hx
    exact mem_fiber.mpr ⟨(mem_filter.mp hx).1,hp⟩
  have Hle := card_le_card Hsub
  by_cases hp : p ∈ B
  · have Hb := (mem_filter.mp hp).2
    rw [if_pos hp]
    split <;> omega
  · have Hb : ¬ (fiber s p).card < 2 := fun h => hp (mem_filter.mpr ⟨mem_univ _,h⟩)
    have H₂ : (fiber s p).card = 2 := by have := fiber_card_le hi p; omega
    rw [if_neg hp]
    by_cases ho : p ∈ O
    · rw [if_pos ho]
      omega
    · rw [if_neg ho]
      have hphase : phase s p = b := by
        by_contra hne
        exact ho (mem_filter.mpr ⟨mem_univ _,H₂,hne⟩)
      have he : fiber t p = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have H₁ := phase_eq hi (Hsub hx)
        have H₂ := (mem_filter.mp (mem_fiber.mp hx).1).2
        have H₃ : b = !b := hphase.symm.trans (H₁.trans H₂)
        cases b <;> contradiction
      simp [he]

private lemma open_deficit {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (s : Finset (Grid m n)) (hi : independent s) (hb : balanced s) :
    s.card + m ≤ 2*(m*n) := by
  by_contra H
  let B := (badBlocks s).card
  have hB : B + s.card ≤ 2*(m*n) := badBlocks_le_deficit hi
  have hBm : B < m := by omega
  obtain ⟨r,c,hc,hr⟩ := clean_cross hi hBm (by omega)
  let b := phase s (r,c)
  have Hgood : 2*(oppositeGood s b).card ≤ B*B-B := opp_good_count hi hc hr
  have Hcount : countColor s (!b) ≤ B+2*(oppositeGood s b).card :=
    countColor_le_bad_good hi b
  have hsize : s.card = 2*countColor s (!b) := by
    have hb' : countColor s true = countColor s false := hb
    have he := card_balance_even hb
    cases b <;> simp_all
  have hmul : B ≤ B*B := by
    cases B with
    | zero => simp
    | succ B => exact Nat.le_mul_of_pos_left _ (by omega)
  have hg : countColor s (!b) ≤ B*B := by omega
  have H₁ : countColor s (!b) ≤ (m-1)*(m-1) :=
    hg.trans (Nat.mul_le_mul (by omega) (by omega))
  have H₂ : m*m ≤ m*n := Nat.mul_le_mul_left m hmn
  have H₃ : (m-1)*(m-1)+m ≤ m*m := by
    have H₄ : m-1+1 = m := by omega
    nlinarith only [H₄,hm, Nat.zero_le (m-1)]
  omega

/-- The claimed upper bound is valid for the open rectangle. -/
lemma open_upper_ordered {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) {k : ℕ}
    (hk : k ∈ attainable m n) : k ≤ 2*(m*(n-1)+m/2) := by
  obtain ⟨s,hi,hb,rfl⟩ := hk
  have H := open_deficit hm hmn s hi hb
  have hb' := card_balance_even hb
  have hd : m*(n-1)+m = m*n := by
    have hp : n-1+1 = n := by omega
    calc
      m*(n-1)+m = m*(n-1)+m*1 := by rw [Nat.mul_one]
      _ = m*(n-1+1) := by rw [Nat.mul_add]
      _ = _ := by rw [hp]
  omega



/-- The entire open-grid assertion, including optimality, with no restriction on orientation. -/
lemma open_isGreatest (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    IsGreatest (attainable m n) (2*(min m n*(max m n-1)+min m n/2)) := by
  refine ⟨(attainable_bounds m n hm hn).1,?_⟩
  intro k hk
  rcases le_total m n with h | h
  · simpa only [min_eq_left h,max_eq_right h] using open_upper_ordered hm h hk
  · obtain ⟨s,hi,hb,hc⟩ := hk
    have hkt : k ∈ attainable n m := ⟨s.map transpose.toEmbedding,
      transpose_independent s hi,transpose_balanced s hb,by simpa only [Finset.card_map] using hc⟩
    simpa only [min_eq_right h,max_eq_left h] using open_upper_ordered hn h hkt


private lemma next_of_lt {k : ℕ} {x y : Fin (2*k)} (h : x.val+1 = y.val) :
    next (k:=k) x = y := by
  apply Fin.ext
  rw [val_next,h,Nat.mod_eq_of_lt y.isLt]

private lemma torIndependent_independent {m n : ℕ} {s : Finset (Grid m n)}
    (h : torIndependent s) : independent s := by
  intro x hx y hy ha
  obtain ⟨hc,hr⟩ | ⟨hr,hc⟩ := adj_cases ha
  · rcases hr with hr | hr
    · apply (h x hx).1
      rwa [next_of_lt (k:=m) hr,Fin.ext hc]
    · apply (h y hy).1
      rwa [next_of_lt (k:=m) hr,← Fin.ext hc]
  · rcases hc with hc | hc
    · apply (h x hx).2
      rwa [next_of_lt (k:=n) hc,Fin.ext hr]
    · apply (h y hy).2
      rwa [next_of_lt (k:=n) hc,← Fin.ext hr]

/-- The toroidal optimum cannot exceed the open-grid optimum. -/
lemma tor_upper_open (m n : ℕ) (hm : 0 < m) (hn : 0 < n) {k : ℕ}
    (hk : k ∈ torAttainable m n) : k ≤ 2*(min m n*(max m n-1)+min m n/2) := by
  obtain ⟨s,hi,hb,hc⟩ := hk
  exact (open_isGreatest m n hm hn).2 ⟨s,torIndependent_independent hi,hb,hc⟩

/-- The toroidal optimum is exact when the smaller half-dimension is one. -/
lemma tor_isGreatest_if_min_one (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hmin : min m n = 1) :
    IsGreatest (torAttainable m n) (2*min m n*(max m n-1)) := by
  refine ⟨(attainable_bounds m n hm hn).2,?_⟩
  intro k hk
  simpa [hmin, Nat.mul_assoc] using tor_upper_open m n hm hn hk


private lemma rotate_disjoint {k : ℕ} (u : Finset (Fin (2*k)))
    (h : ∀ p ∈ u, next (k:=k) p ∉ u) :
    Disjoint u (u.map (finRotate (2*k)).toEmbedding) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨q,hqu,he⟩ := Finset.mem_map.mp hq
  change next (k:=k) q = p at he
  exact h q hqu (he.symm ▸ hp)

/-- No independent set can occupy more than half of an even cycle. -/
lemma cycle_card_le {k : ℕ} (u : Finset (Fin (2*k)))
    (h : ∀ p ∈ u, next (k:=k) p ∉ u) : u.card ≤ k := by
  have H := Finset.card_le_card (Finset.subset_univ (u ∪ u.map (finRotate (2*k)).toEmbedding))
  rw [Finset.card_univ,Fintype.card_fin,Finset.card_union_of_disjoint (rotate_disjoint u h),
    Finset.card_map] at H
  omega

/-- An independent set at half capacity in an even cycle is exactly one parity class. -/
lemma cycle_full_alternates {k : ℕ} (hk : 0 < k) (u : Finset (Fin (2*k)))
    (h : ∀ p ∈ u, next (k:=k) p ∉ u) (hu : u.card = k) :
    ∃ b : Bool, ∀ p, p ∈ u ↔ decide (p.val%2 = 0) = b := by
  let rot := finRotate (2*k)
  have Hcover : u ∪ u.map rot.toEmbedding = univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,Fintype.card_fin,Finset.card_union_of_disjoint (rotate_disjoint u h),
      Finset.card_map,hu]
    omega
  have hnext (p : Fin (2*k)) : next (k:=k) p ∈ u ↔ p ∉ u := by
    constructor
    · exact fun hh hp => h p hp hh
    · intro hn
      have H : next (k:=k) p ∈ u ∪ u.map rot.toEmbedding := by rw [Hcover]; exact Finset.mem_univ _
      rcases Finset.mem_union.mp H with hp | hp
      · exact hp
      · obtain ⟨q,hq,he⟩ := Finset.mem_map.mp hp
        have H : q = p := rot.injective he
        exact (hn (H ▸ hq)).elim
  let f (p : Fin (2*k)) := decide (p ∈ u) == decide (p.val%2 = 0)
  have hcon (x y : Fin (2*k)) (hxy : x.val+1 = y.val) : f x = f y := by
    have H₁ : y ∈ u ↔ x ∉ u := (next_of_lt (k:=k) hxy) ▸ hnext x
    have H₂ : (y.val%2 = 0) ↔ ¬ (x.val%2 = 0) := by omega
    by_cases hxm : x ∈ u <;> by_cases hxp : x.val%2 = 0 <;> simp_all [f]
  let z : Fin (2*k) := ⟨0,by omega⟩
  refine ⟨f z,fun p => ?_⟩
  have hz : f z = f p := interval_const f (fun _ => True)
    (fun x y hxy _ _ => hcon x y hxy) z p (by change 0 ≤ _; omega) (fun _ _ _ => trivial)
  rw [hz]
  by_cases hm : p ∈ u <;> by_cases hp : p.val%2 = 0 <;> simp [f,hm,hp]



private def torRow {m n : ℕ} (s : Finset (Grid m n)) (i : Fin (2*m)) : Finset (Fin (2*n)) :=
  (s.filter (fun p => p.1 = i)).image Prod.snd

private lemma mem_torRow {m n : ℕ} {s : Finset (Grid m n)} {i : Fin (2*m)} {j : Fin (2*n)} :
    j ∈ torRow s i ↔ (i,j) ∈ s := by
  unfold torRow
  constructor
  · rintro h
    obtain ⟨⟨a,b⟩,hm,he⟩ := mem_image.mp h
    obtain ⟨hm,he'⟩ := mem_filter.mp hm
    change b = j at he
    change a = i at he'
    subst a
    subst b
    exact hm
  · exact fun h => mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

private lemma torRow_bound {m n : ℕ} {s : Finset (Grid m n)} (h : torIndependent s)
    (i : Fin (2*m)) : (torRow s i).card ≤ n := by
  apply cycle_card_le (k:=n)
  intro j hj ht
  exact (h (i,j) (mem_torRow.mp hj)).2 (mem_torRow.mp ht)

private lemma sum_torRow {m n : ℕ} (s : Finset (Grid m n)) :
    s.card = ∑ i : Fin (2*m), (torRow s i).card := by
  have H := card_eq_sum_card_fiberwise (f:=Prod.fst) (s:=s)
    (t:=(univ : Finset (Fin (2*m)))) (fun _ _ => mem_univ _)
  rw [H]
  apply sum_congr rfl
  intro i _
  symm
  apply card_image_of_injOn
  intro x hx y hy he
  exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he

private lemma tor_full_row {m n : ℕ} (hn : 0 < n)
    {s : Finset (Grid m n)} (hi : torIndependent s)
    (hsize : 2*m*(n-1) < s.card) :
    ∃ i : Fin (2*m), ∃ b : Bool, ∀ j, (i,j) ∈ s ↔ parity (m:=m) (n:=n) (i,j) = b := by
  have H : ∃ i : Fin (2*m), (torRow s i).card = n := by
    by_contra H
    push Not at H
    have H' : s.card ≤ 2*m*(n-1) := by
      rw [sum_torRow]
      calc
        _ ≤ ∑ _i : Fin (2*m), (n-1) := by
          apply sum_le_sum
          intro i _
          have HH := torRow_bound hi i
          have HH' := H i
          omega
        _ = _ := by simp
    omega
  obtain ⟨i,h⟩ := H
  have hcyc (j : Fin (2*n)) (hj : j ∈ torRow s i) : next (k:=n) j ∉ torRow s i :=
    fun h => (hi (i,j) (mem_torRow.mp hj)).2 (mem_torRow.mp h)
  obtain ⟨b,hb⟩ := cycle_full_alternates hn (torRow s i) hcyc h
  refine ⟨i,decide (i.val%2=0) == b,fun j => ?_⟩
  rw [← mem_torRow,hb]
  change decide (j.val%2=0) = b ↔ decide (i.val%2=j.val%2) = (decide (i.val%2=0) == b)
  cases b <;> by_cases h₁ : i.val%2=0 <;> by_cases h₂ : j.val%2=0 <;>
    simp [h₁,h₂] <;> omega

/-- If the toroidal deficit is less than both side lengths, some fully alternating row and
column share a checkerboard phase. -/
lemma tor_clean_cross {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {s : Finset (Grid m n)} (hi : torIndependent s)
    (hr : 2*m*(n-1) < s.card) (hc : 2*n*(m-1) < s.card) :
    ∃ r : Fin (2*m), ∃ c : Fin (2*n), ∃ b : Bool,
      (∀ j, (r,j) ∈ s ↔ parity (m:=m) (n:=n) (r,j) = b) ∧
      (∀ i, (i,c) ∈ s ↔ parity (m:=m) (n:=n) (i,c) = b) := by
  obtain ⟨r,b,hb⟩ := tor_full_row hn hi hr
  let t := s.map transpose.toEmbedding
  have ht : torIndependent t := transpose_torIndependent s hi
  have hts : 2*n*(m-1) < t.card := by simpa [t] using hc
  obtain ⟨c,b',hCb⟩ := tor_full_row hm ht hts
  have hC (i : Fin (2*m)) : (i,c) ∈ s ↔ parity (m:=m) (n:=n) (i,c) = b' := by
    have Hmem : (c,i) ∈ t ↔ (i,c) ∈ s := by
      constructor
      · intro H
        obtain ⟨p,hp,he⟩ := mem_map.mp H
        have hh : transpose p = transpose (i,c) := he
        exact (transpose.injective hh) ▸ hp
      · exact fun H => mem_map.mpr ⟨(i,c),H,rfl⟩
    have Hpar : parity (m:=n) (n:=m) (c,i) = parity (m:=m) (n:=n) (i,c) :=
      parity_transpose (i,c)
    rw [← Hmem,hCb,Hpar]
  have hEq : b = b' := by
    have H := (hb c).symm.trans (hC r)
    cases b <;> cases b' <;> cases parity (m:=m) (n:=n) (r,c) <;> simp_all
  exact ⟨r,c,b,hb,by simpa only [← hEq] using hC⟩



private def planeEmb (m n : ℕ) : Grid m n ↪ ℤ × ℤ :=
  ⟨fun p => (p.1.val,p.2.val), fun p q h => by
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    apply Prod.ext
    · apply Fin.ext
      change (p.1.val : ℤ) = (q.1.val : ℤ) at h₁
      exact_mod_cast h₁
    · apply Fin.ext
      change (p.2.val : ℤ) = (q.2.val : ℤ) at h₂
      exact_mod_cast h₂⟩

private lemma parityCount_univ {m n : ℕ} (b : Bool) :
    (Finset.univ.filter (fun q : Grid m n => parity q = b)).card = 2*m*n := by
  let R : Grid m n ≃ Grid m n := (finRotate (2*m)).prodCongr (Equiv.refl _)
  let C (b : Bool) := Finset.univ.filter (fun q : Grid m n => parity q = b)
  have hp (q : Grid m n) : parity (R q) = !parity q := by
    have h : parity (R q) ≠ parity q := tor_row_ne_color q
    cases hr : parity (R q) <;> cases hq : parity q <;> simp_all
  have hmap : (C b).map R.toEmbedding = C (!b) := by
    ext q
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp h
      simp only [C,Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
      change parity (R x) = !b
      rw [hp,hx]
    · intro h
      refine Finset.mem_map.mpr ⟨R.symm q, ?_, R.apply_symm_apply q⟩
      simp only [C,Finset.mem_filter,Finset.mem_univ,true_and] at h ⊢
      have hh := hp (R.symm q)
      rw [R.apply_symm_apply,h] at hh
      cases b <;> cases hc : parity (R.symm q) <;> simp_all
  have hcards : (C b).card = (C (!b)).card := by rw [← hmap,Finset.card_map]
  have hdis : Disjoint (C b) (C (!b)) := by
    apply Finset.disjoint_left.mpr
    intro q h₁ h₂
    simp only [C,Finset.mem_filter,Finset.mem_univ,true_and] at h₁ h₂
    cases b <;> simp_all
  have hu : C b ∪ C (!b) = Finset.univ := by
    ext q
    cases b <;> cases h : parity q <;> simp [C,h]
  have hs : (C b).card + (C (!b)).card = 4*m*n := by
    rw [← Finset.card_union_of_disjoint hdis,hu,Finset.card_univ,Fintype.card_prod]
    simp only [Fintype.card_fin]
    ring
  change (C b).card = 2*m*n
  rw [Nat.mul_assoc]
  rw [Nat.mul_assoc] at hs
  omega

private lemma plane_par {m n : ℕ} (p : Grid m n) (b : Bool) (hp : parity p = b) :
    (((planeEmb m n p).1 + (planeEmb m n p).2) % 2) = (if b then 0 else 1) := by
  cases b <;> simp [parity] at hp <;> change (((p.1.val : ℕ) : ℤ) + (p.2.val : ℤ)) % 2 = _ <;>
    simp only [Bool.false_eq_true,if_false,if_true] <;> omega

private lemma lift_planar_neighbor {m n : ℕ} (p : Grid m n)
    (h₁ : 0 < p.1.val) (h₂ : p.1.val + 1 < 2*m)
    (h₃ : 0 < p.2.val) (h₄ : p.2.val + 1 < 2*n)
    (z : ℤ × ℤ)
    (hz : z ∈ ({((planeEmb m n p).1+1,(planeEmb m n p).2),
      ((planeEmb m n p).1-1,(planeEmb m n p).2),
      ((planeEmb m n p).1,(planeEmb m n p).2+1),
      ((planeEmb m n p).1,(planeEmb m n p).2-1)} : Finset (ℤ × ℤ))) :
    ∃ q : Grid m n, adjacent p q ∧ planeEmb m n q = z := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · refine ⟨(⟨p.1.val+1,h₂⟩,p.2), ?_, ?_⟩
    · change p.1.val - (p.1.val+1) + (p.1.val+1-p.1.val) +
        (p.2.val-p.2.val+(p.2.val-p.2.val)) = 1
      omega
    · apply Prod.ext
      · change ((p.1.val+1 : ℕ) : ℤ) = (p.1.val : ℤ)+1
        omega
      · rfl
  · refine ⟨(⟨p.1.val-1,by omega⟩,p.2), ?_, ?_⟩
    · change p.1.val - (p.1.val-1) + (p.1.val-1-p.1.val) +
        (p.2.val-p.2.val+(p.2.val-p.2.val)) = 1
      omega
    · apply Prod.ext
      · change ((p.1.val-1 : ℕ) : ℤ) = (p.1.val : ℤ)-1
        omega
      · rfl
  · refine ⟨(p.1,⟨p.2.val+1,h₄⟩), ?_, ?_⟩
    · change p.1.val-p.1.val+(p.1.val-p.1.val) +
        (p.2.val-(p.2.val+1)+(p.2.val+1-p.2.val)) = 1
      omega
    · apply Prod.ext
      · rfl
      · change ((p.2.val+1 : ℕ) : ℤ) = (p.2.val : ℤ)+1
        omega
  · refine ⟨(p.1,⟨p.2.val-1,by omega⟩), ?_, ?_⟩
    · change p.1.val-p.1.val+(p.1.val-p.1.val) +
        (p.2.val-(p.2.val-1)+(p.2.val-1-p.2.val)) = 1
      omega
    · apply Prod.ext
      · rfl
      · change ((p.2.val-1 : ℕ) : ℤ) = (p.2.val : ℤ)-1
        omega

private lemma physical_capacity {m n : ℕ} {s : Finset (Grid m n)}
    (hi : torIndependent s) (hb : balanced s) (b : Bool)
    (hint : ∀ p ∈ s, parity p = b →
      0 < p.1.val ∧ p.1.val+1 < 2*m ∧ 0 < p.2.val ∧ p.2.val+1 < 2*n) :
    (Expansion.planarNeighbor ((s.filter fun p => parity p = b).map (planeEmb m n))).card
      + (s.filter fun p => parity p = b).card ≤ 2*m*n := by
  let T := (s.filter fun p => parity p = b).map (planeEmb m n)
  let U := Finset.univ.filter (fun p : Grid m n => parity p = (!b) ∧ p ∉ s)
  let B := s.filter fun p => parity p = (!b)
  let C := Finset.univ.filter fun p : Grid m n => parity p = (!b)
  have hN : Expansion.planarNeighbor T ⊆ U.map (planeEmb m n) := by
    intro z hz
    unfold Expansion.planarNeighbor at hz
    obtain ⟨w,hw,hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨hps,hpb⟩ := Finset.mem_filter.mp hp
    obtain ⟨a₁,a₂,a₃,a₄⟩ := hint p hps hpb
    obtain ⟨q,hq,he⟩ := lift_planar_neighbor p a₁ a₂ a₃ a₄ z hz
    have hqnot : q ∉ s := fun hqs => torIndependent_independent hi p hps q hqs hq
    have hqcol : parity q = !b := by
      have hc := adj_ne_color hq
      rw [hpb] at hc
      cases b <;> cases hpq : parity q <;> simp_all
    exact Finset.mem_map.mpr ⟨q,by simp [U,hqcol,hqnot],he⟩
  have hNcard : (Expansion.planarNeighbor T).card ≤ U.card := by
    simpa only [Finset.card_map] using Finset.card_le_card hN
  have hUB : U ∪ B ⊆ C := by
    intro q h
    rcases Finset.mem_union.mp h with h | h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2.1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩
  have hdis : Disjoint U B := by
    apply Finset.disjoint_left.mpr
    intro q hu hq
    exact (Finset.mem_filter.mp hu).2.2 (Finset.mem_filter.mp hq).1
  have hsum : U.card+B.card ≤ 2*m*n := by
    rw [← Finset.card_union_of_disjoint hdis, ← parityCount_univ (m:=m) (n:=n) (!b)]
    exact Finset.card_le_card hUB
  have hbal : (s.filter fun p => parity p = b).card = B.card := by
    change countColor s b = countColor s (!b)
    cases b
    · exact hb.symm
    · exact hb
  rw [hbal]
  exact (Nat.add_le_add_right hNcard _).trans hsum

lemma interior_color_upper {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    {s : Finset (Grid m n)} (hi : torIndependent s) (hb : balanced s) (b : Bool)
    (hint : ∀ p ∈ s, parity p = b →
      0 < p.1.val ∧ p.1.val+1 < 2*m ∧ 0 < p.2.val ∧ p.2.val+1 < 2*n) :
    s.card ≤ 2*m*(n-1) := by
  let K := (s.filter fun p => parity p = b).card
  let T := (s.filter fun p => parity p = b).map (planeEmb m n)
  have hTcard : T.card = K := Finset.card_map _
  have hscard : s.card = 2*K := by
    have hc := card_balance_even hb
    change s.card = 2 * countColor s b
    cases b
    · simp only [balanced] at hb
      rw [← hb]
      omega
    · exact hc
  by_cases hK : K = 0
  · simp [hscard,hK]
  have hTne : T.Nonempty := Finset.card_pos.mp (show 0 < T.card by omega)
  have hp : ∀ p ∈ T, (p.1+p.2)%2 = (if b then 0 else 1) := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
    exact plane_par q b (Finset.mem_filter.mp hq).2
  obtain ⟨r,t,hlo,hhi⟩ := Expansion.planarGrowth T hTne _ hp
  have hcap : (Expansion.planarNeighbor T).card+K ≤ 2*m*n := physical_capacity hi hb b hint
  rw [Nat.mul_assoc] at hcap
  by_contra! hcontra
  have hbad : m*n - m < K := by
    have hg : 2*m*(n-1) = 2*(m*n-m) := by
      rw [Nat.mul_assoc, Nat.mul_sub_left_distrib, Nat.mul_one]
    rw [hg,hscard] at hcontra
    omega
  have hmlo := Nat.mul_le_mul_left m hmn
  have hmle : m ≤ m*n := by simpa using Nat.mul_le_mul_left m (show 1 ≤ n by omega)
  have hsum : r+t ≤ 2*(m-1) := by omega
  have H : (r : ℤ)+(t : ℤ) ≤ 2*((m : ℤ)-1) := by
    have hcast : ((m-1 : ℕ) : ℤ) = (m : ℤ)-1 := by omega
    have hh : (r : ℤ)+(t : ℤ) ≤ (2 : ℤ)*((m-1 : ℕ) : ℤ) := by
      exact_mod_cast hsum
    rwa [hcast] at hh
  have HH : 0 ≤ 2*((m : ℤ)-1)+((r : ℤ)+(t : ℤ)) := by omega
  have hrc : (r : ℤ)*(t : ℤ) ≤ ((m : ℤ)-1)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr H) HH,sq_nonneg ((r : ℤ)-(t : ℤ))]
  have hki : (K : ℤ) ≤ (r : ℤ)*(t : ℤ) := by
    rw [hTcard] at hlo
    exact_mod_cast hlo
  have hh : (m : ℤ)*(n : ℤ)-(m : ℤ) < (K : ℤ) := by
    have hv : ((m*n-m : ℕ) : ℤ) = (m : ℤ)*(n : ℤ)-(m : ℤ) := by
      rw [Nat.cast_sub hmle,Nat.cast_mul]
    have h : ((m*n-m : ℕ) : ℤ) < (K : ℤ) := by exact_mod_cast hbad
    rwa [hv] at h
  have hmnz : (m : ℤ)*(m : ℤ) ≤ (m : ℤ)*(n : ℤ) := by exact_mod_cast hmlo
  have hmz : (1 : ℤ) ≤ m := by exact_mod_cast hm
  nlinarith


/-- Opposite-phase selected vertices avoid a full line and both of its adjacent lines. -/
lemma tor_away_from_full_cross {m n : ℕ} {s : Finset (Grid m n)}
    (hi : torIndependent s) {r : Fin (2*m)} {c : Fin (2*n)} {b : Bool}
    (hr : ∀ j, (r,j) ∈ s ↔ parity (m:=m) (n:=n) (r,j) = b)
    (hc : ∀ i, (i,c) ∈ s ↔ parity (m:=m) (n:=n) (i,c) = b)
    (p : Grid m n) (hp : p ∈ s) (hb : parity p ≠ b) :
    p.1 ≠ r ∧ p.1 ≠ next r ∧ next p.1 ≠ r ∧
      p.2 ≠ c ∧ p.2 ≠ next c ∧ next p.2 ≠ c := by
  obtain ⟨i,j⟩ := p
  have aux {a d : Bool} (h₁ : a ≠ d) (h₂ : a ≠ b) : d = b := by
    cases a <;> cases d <;> cases b <;> simp_all
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro h
    change i = r at h
    subst i
    exact hb ((hr j).mp hp)
  · intro h
    change i = next r at h
    subst i
    have H := tor_row_ne_color (m:=m) (n:=n) (r,j)
    exact (hi (r,j) ((hr j).mpr (aux H hb))).1 hp
  · intro h
    have H := tor_row_ne_color (m:=m) (n:=n) (i,j)
    change next i = r at h
    rw [h] at H
    have HT := (hr j).mpr (aux H.symm hb)
    exact (hi (i,j) hp).1 (by rwa [h])
  · intro h
    change j = c at h
    subst j
    exact hb ((hc i).mp hp)
  · intro h
    change j = next c at h
    subst j
    have H := tor_col_ne_color (m:=m) (n:=n) (i,c)
    exact (hi (i,c) ((hc i).mpr (aux H hb))).2 hp
  · intro h
    have H := tor_col_ne_color (m:=m) (n:=n) (i,j)
    change next j = c at h
    rw [h] at H
    have HT := (hc i).mpr (aux H.symm hb)
    exact (hi (i,j) hp).2 (by rwa [h])


private def shiftGrid {m n : ℕ} [NeZero (2*m)] [NeZero (2*n)]
    (r : Fin (2*m)) (c : Fin (2*n)) : Grid m n ≃ Grid m n where
  toFun p := (p.1+r,p.2+c)
  invFun p := (p.1-r,p.2-c)
  left_inv := fun _ => Prod.ext (add_sub_cancel_right ..) (add_sub_cancel_right ..)
  right_inv := fun _ => Prod.ext (sub_add_cancel ..) (sub_add_cancel ..)

private lemma next_add_right {k : ℕ} [NeZero (2*k)] (a b : Fin (2*k)) :
    next (k:=k) (a+b) = next a + b := by
  simp only [next,finRotate_apply]
  ac_rfl

private lemma parity_shiftGrid {m n : ℕ} [NeZero (2*m)] [NeZero (2*n)]
    (r : Fin (2*m)) (c : Fin (2*n)) (p : Grid m n) :
    parity (shiftGrid r c p) = (parity p == parity (m:=m) (n:=n) (r,c)) := by
  change decide ((p.1+r).val%2=(p.2+c).val%2) =
    (decide (p.1.val%2=p.2.val%2) == decide (r.val%2=c.val%2))
  rw [Fin.val_add, Fin.val_add, Nat.mod_mod_of_dvd _ (by omega), Nat.mod_mod_of_dvd _ (by omega)]
  by_cases h₁ : p.1.val%2=p.2.val%2 <;> by_cases h₂ : r.val%2=c.val%2 <;>
    simp [h₁,h₂] <;> omega

private lemma map_equiv_mem_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (s : Finset β) (p : α) : p ∈ s.map e.symm.toEmbedding ↔ e p ∈ s := by
  constructor
  · intro hp
    obtain ⟨q,hq,he⟩ := mem_map.mp hp
    have h : e.symm q = p := he
    have H := congrArg e h
    rw [e.apply_symm_apply] at H
    exact H ▸ hq
  · intro hp
    exact mem_map.mpr ⟨e p,hp,e.symm_apply_apply p⟩

private lemma shift_torIndependent {m n : ℕ} [NeZero (2*m)] [NeZero (2*n)]
    (r : Fin (2*m)) (c : Fin (2*n)) {s : Finset (Grid m n)} (h : torIndependent s) :
    torIndependent (s.map (shiftGrid r c).symm.toEmbedding) := by
  let e := shiftGrid r c
  intro p hp
  have H := h (e p) ((map_equiv_mem_iff e s p).mp hp)
  constructor <;> intro h
  · apply H.1
    have H' := (map_equiv_mem_iff e s (next p.1,p.2)).mp h
    change (next p.1+r,p.2+c) ∈ s at H'
    change (next (p.1+r),p.2+c) ∈ s
    rwa [next_add_right]
  · apply H.2
    have H' := (map_equiv_mem_iff e s (p.1,next p.2)).mp h
    change (p.1+r,next p.2+c) ∈ s at H'
    change (p.1+r,next (p.2+c)) ∈ s
    rwa [next_add_right]

private lemma bool_beq_eq_iff (a t b : Bool) : (a == t) = (b == t) ↔ a = b := by
  cases a <;> cases t <;> cases b <;> decide

private lemma shift_countColor {m n : ℕ} [NeZero (2*m)] [NeZero (2*n)]
    (r : Fin (2*m)) (c : Fin (2*n)) (s : Finset (Grid m n)) (b : Bool) :
    countColor (s.map (shiftGrid r c).symm.toEmbedding) b =
      countColor s (b == parity (m:=m) (n:=n) (r,c)) := by
  let e := shiftGrid r c
  let d := parity (m:=m) (n:=n) (r,c)
  have hset : (s.map e.symm.toEmbedding).filter (fun p => parity p = b) =
      (s.filter (fun p => parity p = (b == d))).map e.symm.toEmbedding := by
    ext p
    rw [mem_filter, map_equiv_mem_iff, map_equiv_mem_iff, mem_filter]
    rw [parity_shiftGrid, bool_beq_eq_iff]
  unfold countColor
  change ((s.map e.symm.toEmbedding).filter _).card = (s.filter _).card
  rw [hset, Finset.card_map]

private lemma shift_balanced {m n : ℕ} [NeZero (2*m)] [NeZero (2*n)]
    (r : Fin (2*m)) (c : Fin (2*n)) {s : Finset (Grid m n)} (h : balanced s) :
    balanced (s.map (shiftGrid r c).symm.toEmbedding) := by
  unfold balanced at *
  rw [shift_countColor,shift_countColor]
  cases parity (m:=m) (n:=n) (r,c)
  · exact h.symm
  · exact h

private lemma away_from_zero {k : ℕ} [NeZero (2*k)] (p : Fin (2*k))
    (h0 : p ≠ 0) (h1 : p ≠ next 0) (hL : next p ≠ 0) :
    2 ≤ p.val ∧ p.val+1 < 2*k := by
  have hk : 0 < k := by have H := NeZero.ne (2*k); omega
  have h0' : p.val ≠ 0 := fun h => h0 (Fin.ext h)
  have h1' : p.val ≠ 1 := by
    intro h
    apply h1
    apply Fin.ext
    rw [val_next]
    simp only [Fin.val_zero,zero_add]
    rw [Nat.mod_eq_of_lt (by omega)]
    exact h
  have hL' : p.val+1 ≠ 2*k := by
    intro h
    apply hL
    apply Fin.ext
    rw [val_next,h,Nat.mod_self,Fin.val_zero]
  have Hp := p.isLt
  omega

/-- A dense toroidal configuration can be reindexed so that the opposite checkerboard class
is strictly interior, i.e. no ordinary neighbor of an opposite-phase point needs to wrap. -/
lemma tor_normalized {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {s : Finset (Grid m n)} (hi : torIndependent s) (hb : balanced s)
    (hr : 2*m*(n-1) < s.card) (hc : 2*n*(m-1) < s.card) :
    ∃ t : Finset (Grid m n), t.card = s.card ∧ torIndependent t ∧ balanced t ∧
      ∃ b : Bool, ∀ p ∈ t, parity p ≠ b →
        2 ≤ p.1.val ∧ p.1.val+1 < 2*m ∧ 2 ≤ p.2.val ∧ p.2.val+1 < 2*n := by
  let _ : NeZero (2*m) := ⟨by omega⟩
  let _ : NeZero (2*n) := ⟨by omega⟩
  obtain ⟨r,c,b,hR,hC⟩ := tor_clean_cross hm hn hi hr hc
  let e := shiftGrid r c
  let t := s.map e.symm.toEmbedding
  let d := parity (m:=m) (n:=n) (r,c)
  let b' := b == d
  have Hb : (b' == d) = b := by
    change ((b == d) == d) = b
    cases b <;> cases d <;> decide
  have ht : torIndependent t := shift_torIndependent r c hi
  have hR' (j : Fin (2*n)) : ((0,j) : Grid m n) ∈ t ↔ parity (m:=m) (n:=n) (0,j) = b' := by
    rw [map_equiv_mem_iff]
    have he : e (0,j) = (r,j+c) := by
      change ((0+r,j+c) : Grid m n) = _
      rw [zero_add]
    rw [← bool_beq_eq_iff _ d b',Hb,← parity_shiftGrid]
    change e (0,j) ∈ s ↔ parity (e (0,j)) = b
    rw [he]
    exact hR (j+c)
  have hC' (i : Fin (2*m)) : ((i,0) : Grid m n) ∈ t ↔ parity (m:=m) (n:=n) (i,0) = b' := by
    rw [map_equiv_mem_iff]
    have he : e (i,0) = (i+r,c) := by
      change ((i+r,0+c) : Grid m n) = _
      rw [zero_add]
    rw [← bool_beq_eq_iff _ d b',Hb,← parity_shiftGrid]
    change e (i,0) ∈ s ↔ parity (e (i,0)) = b
    rw [he]
    exact hC (i+r)
  refine ⟨t,Finset.card_map e.symm.toEmbedding,ht,shift_balanced r c hb,b',?_⟩
  intro p hp H
  obtain ⟨h0,h1,hL,h0',h1',hL'⟩ := tor_away_from_full_cross ht hR' hC' p hp H
  exact ⟨(away_from_zero p.1 h0 h1 hL).1,(away_from_zero p.1 h0 h1 hL).2,
    (away_from_zero p.2 h0' h1' hL').1,(away_from_zero p.2 h0' h1' hL').2⟩


private lemma relative_threshold {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    2*n*(m-1) ≤ 2*m*(n-1) := by
  have H (a b : ℕ) (hb : 0 < b) : a*(b-1)+a = a*b := by
    calc
      a*(b-1)+a = a*(b-1)+a*1 := by simp
      _ = a*(b-1+1) := by rw [Nat.mul_add]
      _ = a*b := by congr 1; omega
  have H₁ := H m n (by omega)
  have H₂ := H n m hm
  rw [Nat.mul_comm n m] at H₂
  simp only [Nat.mul_assoc]
  omega

private lemma final_of_capacity
    (capacity : ∀ {m n : ℕ}, 0 < m → m ≤ n → ∀ {s : Finset (Grid m n)},
      torIndependent s → balanced s → ∀ b : Bool,
      (∀ p ∈ s, parity p = b → 0 < p.1.val ∧ p.1.val+1 < 2*m ∧
        0 < p.2.val ∧ p.2.val+1 < 2*n) → s.card ≤ 2*m*(n-1)) :
    ∀ m n : ℕ, 0 < m → 0 < n →
    IsGreatest (attainable m n) (2*(min m n*(max m n-1)+min m n/2)) ∧
    IsGreatest (torAttainable m n) (2*min m n*(max m n-1)) := by
  have upper {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m ≤ n)
      {s : Finset (Grid m n)} (hi : torIndependent s) (hb : balanced s) :
      s.card ≤ 2*m*(n-1) := by
    by_contra hbad
    have hR : 2*m*(n-1) < s.card := by omega
    have hC := (relative_threshold hm h).trans_lt hR
    obtain ⟨t,htcard,hti,htb,b,hterior⟩ := tor_normalized hm hn hi hb hR hC
    have hh := capacity hm h hti htb (!b) (by
      intro p hp hcolor
      have hne : parity p ≠ b := by rw [hcolor]; cases b <;> decide
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hterior p hp hne
      exact ⟨by omega,h₂,by omega,h₄⟩)
    omega
  intro m n hm hn
  refine ⟨open_isGreatest m n hm hn,(attainable_bounds m n hm hn).2,?_⟩
  intro k hk
  obtain ⟨s,hi,hb,hc⟩ := hk
  rcases le_total m n with h | h
  · simp only [min_eq_left h,max_eq_right h,← hc]
    exact upper hm hn h hi hb
  · simp only [min_eq_right h,max_eq_left h,← hc]
    have H := upper hn hm h (transpose_torIndependent s hi) (transpose_balanced s hb)
    simpa only [Finset.card_map] using H


theorem solution_proof : ∀ m n : ℕ, 0 < m → 0 < n →
    IsGreatest (attainable m n) (2*(min m n*(max m n-1)+min m n/2)) ∧
    IsGreatest (torAttainable m n) (2*min m n*(max m n-1)) := by
  apply final_of_capacity
  intro m n hm hmn s hi hb b hint
  exact interior_color_upper hm hmn hi hb b hint

end OMA.S_mo_141686

open OMA.S_mo_141686 in
theorem OMA.solution : type_of% @OMA.S_mo_141686.main := by
  exact solution_proof

