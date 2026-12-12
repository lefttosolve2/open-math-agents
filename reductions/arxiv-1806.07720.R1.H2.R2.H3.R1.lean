import OMAReductions.R_arxiv_1806_07720_R1_H2_R2

-- Reduction arxiv-1806.07720.R1.H2.R2.H3.R1 of step arxiv-1806.07720.R1.H2.R2.H3
-- Credit: @para1lel

/-!
A uniform reduction of the off-diagonal loose-cycle conjecture to upper
bounds with the smaller cycle of length at least four.

The triangle case is known (Omidi and Shahsiah, arXiv:1602.05386,
Lemma 4.1 and Theorem 4.7). Here we deduce it directly from the quadrangle
case by a five-edge splice. The same argument works even for triples.

Each edge has two joint vertices, a marked private vertex, and a block
of k-3 extra private vertices. We permute the marked and joint vertices
separately from the blocks. Thus the short constructions depend only on
small integer labels, with no search or case distinction in k.
-/

namespace OMA.R_arxiv_1806_07720_R1_H2_R2_H3_R1

open OMA.S_arxiv_1806_07720 Finset

/-- Upper bounds against a quadrangle. -/
def H1 : Prop := ∀ k n : ℕ, 3 ≤ k → 5 ≤ n → RamseyProp k n 4 ((k-1)*n+1)

/-- Upper bounds against a cycle of length at least five. -/
def H2 : Prop := ∀ k n m : ℕ, 3 ≤ k → 5 ≤ m → m < n →
  RamseyProp k n m ((k-1)*n+(m-1)/2)

-- The last position of a row is the first position of the following row.
lemma end_pos {d n i : ℕ} (hi : i < n) :
    (i*d+d) % (d*n) = d * (if i+1 = n then 0 else i+1) := by
  rw [show i*d+d = d*(i+1) by ring, Nat.mul_mod_mul_left]
  split
  · next h => rw [h, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (by omega)]

private lemma in_row {d n i j : ℕ} (hi : i < n) (hj : j < d) : i*d+j < d*n := by
  have h := Nat.mul_le_mul_right d hi
  rw [Nat.succ_mul] at h
  rw [Nat.mul_comm d n]
  omega

-- Red edges avoid a final pool of at most floor((m-1)/2) vertices.
-- Distinguish the at most two incidences at any vertex by whether the
-- selected position in its edge is the last position.
private lemma sharp {d n m N : ℕ} (hd : 2 ≤ d) (hn : 0 < n) (hm : 0 < m)
    (h : RamseyProp (d+1) n m N) : d*n+(m-1)/2 ≤ N := by
  classical
  by_contra! small
  have hdn : 0 < d*n := by positivity
  have hdm : 0 < d*m := by positivity
  let col := fun s : Finset (Fin N) => decide (∀ v ∈ s, v.val < d*n-1)
  rcases h col with ⟨f,inj,red⟩ | ⟨f,inj,blue⟩
  · change Set.InjOn f (Set.Iio (d*n)) at inj
    have inside (x : Fin (d*n)) : (f x.val).val < d*n-1 := by
      have ix : x.val/d < n := (Nat.div_lt_iff_lt_mul (by omega)).mpr
        (by rw [Nat.mul_comm n d]; exact x.isLt)
      have hh := of_decide_eq_true (red _ ix)
      apply hh _
      refine mem_image.mpr ⟨x.val%d, mem_range.mpr (by have := Nat.mod_lt x.val (show 0<d by omega); omega), ?_⟩
      rw [Nat.add_sub_cancel, Nat.mul_comm (x.val / d), Nat.div_add_mod, Nat.mod_eq_of_lt x.isLt]
    let e (x : Fin (d*n)) : Fin (d*n-1) := ⟨_,inside x⟩
    have ie : Function.Injective e := fun x y eq =>
      Fin.ext (inj x.isLt y.isLt (Fin.ext (congrArg (@Fin.val (d*n-1)) eq)))
    have le := Fintype.card_le_of_injective e ie
    simp only [Fintype.card_fin] at le
    omega
  · change Set.InjOn f (Set.Iio (d*m)) at inj
    have hit (i : Fin m) : ∃ j : ℕ, j ≤ d ∧ d*n-1 ≤ (f ((i.val*d+j)%(d*m))).val := by
      have hb := blue i.val i.isLt
      simp only [col, Nat.add_sub_cancel, decide_eq_false_iff_not, forall_mem_image,
        mem_range] at hb
      push Not at hb
      obtain ⟨j,hj,hv⟩ := hb
      exact ⟨j,by omega,hv⟩
    choose j hj hv using hit
    let pos (i : Fin m) := (i.val*d+j i)%(d*m)
    let e (i : Fin m) : Fin ((m-1)/2) × Bool :=
      (⟨(f (pos i)).val - (d*n-1), by
        have hi : d*n-1 ≤ (f (pos i)).val := hv i
        have := (f (pos i)).isLt
        omega⟩, decide (j i = d))
    have ie : Function.Injective e := by
      intro i l eq
      have he : (f (pos i)).val - (d*n-1) = (f (pos l)).val - (d*n-1) :=
        congrArg (fun x => x.1.val) eq
      have hi : d*n-1 ≤ (f (pos i)).val := hv i
      have hl : d*n-1 ≤ (f (pos l)).val := hv l
      have feq : f (pos i) = f (pos l) := Fin.ext (by omega)
      have heq : pos i = pos l := inj (Nat.mod_lt _ hdm) (Nat.mod_lt _ hdm) feq
      have flags : decide (j i = d) = decide (j l = d) := congrArg Prod.snd eq
      simp only [decide_eq_decide] at flags
      unfold pos at heq
      apply Fin.ext
      by_cases hi' : j i = d
      · rw [hi', flags.mp hi', end_pos i.isLt, end_pos l.isLt] at heq
        have := Nat.eq_of_mul_eq_mul_left (show 0 < d by omega) heq
        split_ifs at this <;> omega
      · have ji : j i < d := by have := hj i; omega
        have jl : j l < d := by have := hj l; omega
        rw [Nat.mod_eq_of_lt (in_row i.isLt ji), Nat.mod_eq_of_lt (in_row l.isLt jl),
          Nat.mul_comm i.val, Nat.mul_comm l.val] at heq
        have hdiv := congrArg (fun x => x/d) heq
        simp only [Nat.mul_add_div (show 0<d by omega), Nat.div_eq_of_lt ji,
          Nat.div_eq_of_lt jl, Nat.add_zero] at hdiv
        exact hdiv
    have le := Fintype.card_le_of_injective e ie
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at le
    omega

variable {N d n : ℕ}

-- Separate the two marked positions in a row, its private block, and
-- the first position of the following row.
private lemma expand (hd : 2 ≤ d) {i : ℕ} (hi : i < n) (f : ℕ → Fin N) :
    (range (d+1)).image (fun j => f ((i*d+j)%(d*n))) =
      insert (f (d*i)) (insert (f (d*i+1))
        (insert (f (d*(if i+1=n then 0 else i+1)))
          ((range (d-2)).image (fun j => f (d*i+(j+2)))))) := by
  have row (j : ℕ) (hj : j < d) : (i*d+j)%(d*n) = d*i+j := by
    rw [Nat.mod_eq_of_lt (in_row hi hj), Nat.mul_comm]
  ext v
  simp only [mem_insert, mem_image, mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩
    rcases (show j=0 ∨ j=1 ∨ j=d ∨ 2 ≤ j ∧ j<d by omega) with rfl|rfl|rfl|⟨h,h'⟩
    · exact .inl (by rw [row 0 (by omega), Nat.add_zero])
    · exact .inr (.inl (by rw [row 1 (by omega)]))
    · exact .inr (.inr (.inl (by rw [end_pos hi])))
    · exact .inr (.inr (.inr ⟨j-2, by omega, by rw [row j h', Nat.sub_add_cancel h]⟩))
  · rintro (rfl|rfl|rfl|⟨j,hj,rfl⟩)
    · exact ⟨0, by omega, by rw [row 0 (by omega), Nat.add_zero]⟩
    · exact ⟨1, by omega, by rw [row 1 (by omega)]⟩
    · exact ⟨d, by omega, by rw [end_pos hi]⟩
    · exact ⟨j+2, by omega, by rw [row _ (by omega)]⟩

-- Reassemble a loose cycle after independent injections of the 2m
-- distinguished labels and of the m blocks into a supply of n rows.
private lemma redraw (hd : 2 ≤ d) (f : ℕ → Fin N) (inj : Set.InjOn f (Set.Iio (d*n)))
    (col : Finset (Fin N) → Bool) (C : Finset ℕ → ℕ → Bool)
    (spec : ∀ x y z p, C {x,y,z} p = col
      (insert (f (d*(x/2)+x%2)) (insert (f (d*(y/2)+y%2)) (insert (f (d*(z/2)+z%2))
        ((range (d-2)).image fun j => f (d*p+(j+2)))))))
    (m : ℕ) (g p : ℕ → ℕ) (b : Bool)
    (hg : ∀ i : Fin (2*m), g i.val < 2*n)
    (ig : ∀ i j : Fin (2*m), g i.val = g j.val → i = j)
    (hp : ∀ i : Fin m, p i.val < n)
    (ip : ∀ i j : Fin m, p i.val = p j.val → i = j)
    (hc : ∀ i : Fin m, C {g (2*i.val), g (2*i.val+1),
      g (if i.val+1=m then 0 else 2*i.val+2)} (p i.val) = b) :
    HasCycle N (d+1) m col b := by
  let row (i j : ℕ) : ℕ × ℕ :=
    if j < 2 then (g (2*i+j) / 2, g (2*i+j) % 2) else (p i,j)
  have rangeRow (i j : ℕ) (hi : i < m) (hj : j < d) : (row i j).1 < n ∧ (row i j).2 < d := by
    unfold row
    split
    · have he : g (2*i+j) < 2*n := hg ⟨_, by omega⟩
      simp only
      omega
    · exact ⟨hp ⟨i,hi⟩, hj⟩
  have rowInj {i j k l : ℕ} (hi : i < m) (hk : k < m) (e : row i j = row k l) :
      i=k ∧ j=l := by
    unfold row at e
    split_ifs at e <;> simp only [Prod.mk.injEq] at e
    · have he : g (2*i+j) = g (2*k+l) := by omega
      have hle : 2*i+j = 2*k+l := congrArg Fin.val (ig ⟨_, by omega⟩ ⟨_, by omega⟩ he)
      omega
    · omega
    · omega
    · exact ⟨congrArg Fin.val (ip ⟨i,hi⟩ ⟨k,hk⟩ e.1), e.2⟩
  let code (v : ℕ × ℕ) := d*v.1 + v.2
  let r (x : ℕ) := row (x/d) (x%d)
  let F (x : ℕ) := f (code (r x))
  have dpos : 0 < d := by omega
  have quot {x : ℕ} (hx : x < d*m) : x/d < m :=
    (Nat.div_lt_iff_lt_mul dpos).mpr (by rw [Nat.mul_comm]; exact hx)
  have bound {x : ℕ} (hx : x < d*m) : (r x).1 < n ∧ (r x).2 < d :=
    rangeRow _ _ (quot hx) (Nat.mod_lt _ dpos)
  have safe {x : ℕ} (hx : x < d*m) : code (r x) < d*n := by
    unfold code
    rw [Nat.mul_comm d (r x).1]
    exact in_row (bound hx).1 (bound hx).2
  have row_eq (i j : ℕ) (hj : j < d) : F (d*i+j) = f (code (row i j)) := by
    simp only [F, r, Nat.mul_add_div dpos, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj, Nat.add_zero]
  refine ⟨F, ?_, ?_⟩
  · change Set.InjOn F (Set.Iio (d*m))
    intro x hx y hy he
    have eq : code (r x) = code (r y) := inj (safe hx) (safe hy) he
    have q := congrArg (fun z => z/d) eq
    have t := congrArg (fun z => z%d) eq
    simp only [code, Nat.mul_add_div dpos, Nat.mul_add_mod, Nat.mod_eq_of_lt (bound hx).2,
      Nat.mod_eq_of_lt (bound hy).2, Nat.div_eq_of_lt (bound hx).2,
      Nat.div_eq_of_lt (bound hy).2, Nat.add_zero] at q t
    have h := rowInj (j := x%d) (l := y%d) (quot hx) (quot hy) (Prod.ext q t)
    rw [← Nat.div_add_mod x d, h.1, h.2, Nat.div_add_mod]
  · intro i hi
    rw [Nat.add_sub_cancel, expand hd hi]
    have h := hc ⟨i,hi⟩
    simp only [spec, show (2*i+2) = 2*(i+1) by ring] at h
    have first (u : ℕ) : F (d*u) = f (d*(g (2*u)/2) + g (2*u)%2) := by
      simpa [row,code] using row_eq u 0 (by omega)
    have second : F (d*i+1) = f (d*(g (2*i+1)/2) + g (2*i+1)%2) := by
      simpa [row,code] using row_eq i 1 (by omega)
    have rest : (range (d-2)).image (fun j => F (d*i+(j+2))) =
        (range (d-2)).image (fun j => f (d*p i+(j+2))) := by
      apply image_congr
      intro j hj
      have := mem_range.mp hj
      simpa [row,code] using row_eq i (j+2) (by omega)
    rw [first, second, first, rest]
    split <;> rename_i h' <;> simpa only [h', if_true, if_false, Nat.mul_zero] using h

-- To force a red edge, give the six distinguished positions of a
-- triangle whose other two edges are edges i,j of the blue quadrangle.
private lemma force_edge (hn : 5 ≤ n) (col : Finset (Fin N) → Bool) (C : Finset ℕ → ℕ → Bool)
    (cycles : ∀ (m : ℕ) (g p : ℕ → ℕ) (b : Bool),
      (∀ i : Fin (2*m), g i.val < 2*n) →
      (∀ i j : Fin (2*m), g i.val = g j.val → i = j) →
      (∀ i : Fin m, p i.val < n) →
      (∀ i j : Fin m, p i.val = p j.val → i = j) →
      (∀ i : Fin m, C {g (2*i.val), g (2*i.val+1),
        g (if i.val+1=m then 0 else 2*i.val+2)} (p i.val) = b) →
      HasCycle N (d+1) m col b)
    (quad : ∀ i : Fin 4, C {2*i.val,2*i.val+1,(2*i.val+2)%8} i.val = false)
    (noTri : ¬ HasCycle N (d+1) 3 col false) :
    ∀ (a b c p i j : ℕ) (L : List ℕ),
    (∀ x : Fin 6, L.getD x.val 0 < 2*n) →
    (∀ x y : Fin 6, L.getD x.val 0 = L.getD y.val 0 → x = y) →
    i < 4 → j < 4 → p < n → i ≠ j → p ≠ i → p ≠ j →
    ({L.getD 0 0,L.getD 1 0,L.getD 2 0} : Finset ℕ) = {2*i,2*i+1,(2*i+2)%8} →
    ({L.getD 2 0,L.getD 3 0,L.getD 4 0} : Finset ℕ) = {2*j,2*j+1,(2*j+2)%8} →
    ({L.getD 4 0,L.getD 5 0,L.getD 0 0} : Finset ℕ) = {a,b,c} → C {a,b,c} p = true := by
  intro a b c p i j L bound inj hi hj hp hij hpi hpj e1 e2 e3
  by_contra! bad
  have hbad : C {a,b,c} p = false := by simpa using bad
  apply noTri
  refine cycles 3 (fun x => L.getD x 0) (fun x => [i,j,p].getD x 0) false bound inj ?_ ?_ ?_
  · intro x
    fin_cases x <;> first | exact (show i < n by omega) | exact (show j < n by omega) | exact hp
  · intro x y
    fin_cases x <;> fin_cases y <;> simp [List.getD, hij,hpi,hpj,Ne.symm hij,Ne.symm hpi,Ne.symm hpj]
  · intro x
    fin_cases x
    · change C {L.getD 0 0,L.getD 1 0,L.getD 2 0} i = false
      rw [e1]; exact quad ⟨i,hi⟩
    · change C {L.getD 2 0,L.getD 3 0,L.getD 4 0} j = false
      rw [e2]; exact quad ⟨j,hj⟩
    · change C {L.getD 4 0,L.getD 5 0,L.getD 0 0} p = false
      rw [e3]; exact hbad

-- For n=5,...,8, close a cycle on the forced edges alone. For all larger
-- n replace the first edge of a disjoint red (n-4)-cycle (row 4) by
-- a path of five forced edges from label 8 to label 10. This path uses
-- exactly the first five blocks. Rows 5,...,n-1 stay unchanged.
set_option maxHeartbeats 3800000 in
private lemma splice (hn : 5 ≤ n) (col : Finset (Fin N) → Bool) (C : Finset ℕ → ℕ → Bool)
    (cycles : ∀ (m : ℕ) (g p : ℕ → ℕ) (b : Bool),
      (∀ i : Fin (2*m), g i.val < 2*n) →
      (∀ i j : Fin (2*m), g i.val = g j.val → i = j) →
      (∀ i : Fin m, p i.val < n) →
      (∀ i j : Fin m, p i.val = p j.val → i = j) →
      (∀ i : Fin m, C {g (2*i.val), g (2*i.val+1),
        g (if i.val+1=m then 0 else 2*i.val+2)} (p i.val) = b) →
      HasCycle N (d+1) m col b)
    (quad : ∀ i : Fin 4, C {2*i.val,2*i.val+1,(2*i.val+2)%8} i.val = false)
    (noTri : ¬ HasCycle N (d+1) 3 col false)
    (tailRed : 9 ≤ n → ∀ i, 5 ≤ i → i < n →
      C {2*i,2*i+1,if i+1=n then 8 else 2*i+2} i = true) : HasCycle N (d+1) n col true := by
  have force := force_edge hn col C cycles quad noTri
  rcases (show n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ 9 ≤ n by omega) with rfl|rfl|rfl|rfl|large
  · refine cycles 5 (fun x => [0,4,1,5,2,8,6,7,3,9].getD x 0) (fun i => [0,3,1,4,2].getD i 0) true
      (by decide) (by decide) (by decide) (by decide) ?_
    intro i
    fin_cases i
    · apply force 0 4 1 0 2 3 [4,5,6,7,0,1] <;> decide
    · apply force 1 5 2 3 1 2 [2,3,4,6,5,1] <;> decide
    · apply force 2 8 6 1 3 0 [6,7,0,1,2,8] <;> decide
    · apply force 6 7 3 4 1 2 [3,2,4,5,6,7] <;> decide
    · apply force 3 9 0 2 0 1 [0,1,2,4,3,9] <;> decide
  · refine cycles 6 (fun x => [0,4,1,6,2,8,7,9,5,10,3,11].getD x 0) (fun i => [0,3,1,4,5,2].getD i 0) true
      (by decide) (by decide) (by decide) (by decide) ?_
    intro i
    fin_cases i
    · apply force 0 4 1 0 2 3 [4,5,6,7,0,1] <;> decide
    · apply force 1 6 2 3 1 2 [2,3,4,5,6,1] <;> decide
    · apply force 2 8 7 1 3 0 [7,6,0,1,2,8] <;> decide
    · apply force 7 9 5 4 2 3 [5,4,6,0,7,9] <;> decide
    · apply force 5 10 3 5 1 2 [3,2,4,6,5,10] <;> decide
    · apply force 3 11 0 2 0 1 [0,1,2,4,3,11] <;> decide
  · refine cycles 7 (fun x => [0,4,1,8,3,9,6,10,2,11,7,12,5,13].getD x 0) (fun i => [0,2,3,4,1,5,6].getD i 0) true
      (by decide) (by decide) (by decide) (by decide) ?_
    intro i
    fin_cases i
    · apply force 0 4 1 0 2 3 [4,5,6,7,0,1] <;> decide
    · apply force 1 8 3 2 0 1 [1,0,2,4,3,8] <;> decide
    · apply force 3 9 6 3 1 2 [3,2,4,5,6,9] <;> decide
    · apply force 6 10 2 4 1 2 [2,3,4,5,6,10] <;> decide
    · apply force 2 11 7 1 3 0 [7,6,0,1,2,11] <;> decide
    · apply force 7 12 5 5 2 3 [5,4,6,0,7,12] <;> decide
    · apply force 5 13 0 6 2 3 [5,4,6,7,0,13] <;> decide
  · refine cycles 8 (fun x => [0,8,3,9,1,10,6,11,2,12,5,13,7,14,4,15].getD x 0) (fun i => [2,3,1,0,4,5,6,7].getD i 0) true
      (by decide) (by decide) (by decide) (by decide) ?_
    intro i
    fin_cases i
    · apply force 0 8 3 2 0 1 [0,1,2,4,3,8] <;> decide
    · apply force 3 9 1 3 0 1 [1,0,2,4,3,9] <;> decide
    · apply force 1 10 6 1 3 0 [6,7,0,2,1,10] <;> decide
    · apply force 6 11 2 0 1 2 [2,3,4,5,6,11] <;> decide
    · apply force 2 12 5 4 1 2 [2,3,4,6,5,12] <;> decide
    · apply force 5 13 7 5 2 3 [5,4,6,0,7,13] <;> decide
    · apply force 7 14 4 6 2 3 [4,5,6,0,7,14] <;> decide
    · apply force 4 15 0 7 0 1 [0,1,2,3,4,15] <;> decide
  let g (x : ℕ) := if x < 10 then [8,3,0,4,1,6,2,9,5,7].getD x 0 else x
  let p (i : ℕ) := if i < 5 then [2,0,3,4,1].getD i 0 else i
  have gsmall : ∀ x : Fin 10, g x.val < 10 := by decide +revert
  have ginj : ∀ x y : Fin 10, g x.val = g y.val → x = y := by decide +revert
  have psmall : ∀ i : Fin 5, p i.val < 5 := by decide +revert
  have pinj : ∀ i j : Fin 5, p i.val = p j.val → i = j := by decide +revert
  have glarge (x : ℕ) (h : 10 ≤ x) : g x = x := if_neg (by omega)
  have plarge (i : ℕ) (h : 5 ≤ i) : p i = i := if_neg (by omega)
  refine cycles n g p true ?_ ?_ ?_ ?_ ?_
  · intro i
    by_cases hi : i.val < 10
    · exact lt_of_lt_of_le (gsmall ⟨_,hi⟩) (by omega)
    · rw [glarge _ (by omega)]; exact i.isLt
  · intro i j h
    apply Fin.ext
    by_cases hi : i.val < 10 <;> by_cases hj : j.val < 10
    · exact congrArg (@Fin.val 10) (ginj ⟨_,hi⟩ ⟨_,hj⟩ h)
    · have : g i.val < 10 := gsmall ⟨_,hi⟩
      rw [glarge _ (by omega : 10 ≤ j.val)] at h
      omega
    · have : g j.val < 10 := gsmall ⟨_,hj⟩
      rw [glarge _ (by omega : 10 ≤ i.val)] at h
      omega
    · rwa [glarge _ (by omega : 10 ≤ i.val), glarge _ (by omega : 10 ≤ j.val)] at h
  · intro i
    by_cases hi : i.val < 5
    · exact lt_of_lt_of_le (psmall ⟨_,hi⟩) (by omega)
    · rw [plarge _ (by omega)]; exact i.isLt
  · intro i j h
    apply Fin.ext
    by_cases hi : i.val < 5 <;> by_cases hj : j.val < 5
    · exact congrArg (@Fin.val 5) (pinj ⟨_,hi⟩ ⟨_,hj⟩ h)
    · have : p i.val < 5 := psmall ⟨_,hi⟩
      rw [plarge _ (by omega : 5 ≤ j.val)] at h
      omega
    · have : p j.val < 5 := psmall ⟨_,hj⟩
      rw [plarge _ (by omega : 5 ≤ i.val)] at h
      omega
    · rwa [plarge _ (by omega : 5 ≤ i.val), plarge _ (by omega : 5 ≤ j.val)] at h
  · intro i
    by_cases hi : 5 ≤ i.val
    · rw [glarge (2*i.val) (by omega), glarge (2*i.val+1) (by omega), plarge i.val hi]
      have h := tailRed large i.val hi i.isLt
      split <;> rename_i h'
      · rw [if_pos h'] at h; exact h
      · rw [if_neg h'] at h; rw [glarge _ (by omega)]; exact h
    rw [if_neg (by omega : i.val + 1 ≠ n)]
    have hi' : i.val ≤ 4 := by omega
    interval_cases i.val
    · apply force 8 3 0 2 0 1 [0,1,2,4,3,8]
      · exact fun x => lt_of_lt_of_le ((by decide : ∀ i : Fin 6, ([0,1,2,4,3,8] : List ℕ).getD i.val 0 < 18) x) (by omega)
      all_goals first | decide | omega
    · apply force 0 4 1 0 2 3 [4,5,6,7,0,1]
      · exact fun x => lt_of_lt_of_le ((by decide : ∀ i : Fin 6, ([4,5,6,7,0,1] : List ℕ).getD i.val 0 < 18) x) (by omega)
      all_goals first | decide | omega
    · apply force 1 6 2 3 1 2 [2,3,4,5,6,1]
      · exact fun x => lt_of_lt_of_le ((by decide : ∀ i : Fin 6, ([2,3,4,5,6,1] : List ℕ).getD i.val 0 < 18) x) (by omega)
      all_goals first | decide | omega
    · apply force 2 9 5 4 1 2 [2,3,4,6,5,9]
      · exact fun x => lt_of_lt_of_le ((by decide : ∀ i : Fin 6, ([2,3,4,6,5,9] : List ℕ).getD i.val 0 < 18) x) (by omega)
      all_goals first | decide | omega
    · apply force 5 7 10 1 2 3 [5,4,6,0,7,10]
      · exact fun x => lt_of_lt_of_le ((by decide : ∀ i : Fin 6, ([5,4,6,0,7,10] : List ℕ).getD i.val 0 < 18) x) (by omega)
      all_goals first | decide | omega

-- The first four rows are a blue quadrangle. The remaining n-4
-- rows form a red cycle whenever its length is at least five.
set_option maxHeartbeats 1200000 in
private lemma on_tape (hd : 2 ≤ d) (hn : 5 ≤ n) (col : Finset (Fin N) → Bool)
    (noTri : ¬ HasCycle N (d+1) 3 col false) (f : ℕ → Fin N)
    (inj : Set.InjOn f (Set.Iio (d*n)))
    (blue : ∀ i < 4, col ((range (d+1)).image (fun j => f ((i*d+j)%(d*4)))) = false)
    (red : 9 ≤ n → ∀ i < n-4, col ((range (d+1)).image
      (fun j => f (d*4+((i*d+j)%(d*(n-4)))))) = true) : HasCycle N (d+1) n col true := by
  let X := fun t => f (d*(t/2)+t%2)
  let C (s : Finset ℕ) (p : ℕ) := col
    (s.image X ∪ (range (d-2)).image (fun j => f (d*p+(j+2))))
  have spec (x y z p : ℕ) : C {x,y,z} p = col
      (insert (f (d*(x/2)+x%2)) (insert (f (d*(y/2)+y%2)) (insert (f (d*(z/2)+z%2))
        ((range (d-2)).image fun j => f (d*p+(j+2)))))) := by
    simp [C, X, insert_union, singleton_union]
  have mk (i l : ℕ) : C {2*i,2*i+1,2*l} i = col
      (insert (f (d*i)) (insert (f (d*i+1)) (insert (f (d*l))
        ((range (d-2)).image fun j => f (d*i+(j+2)))))) := by
    rw [spec, show 2*i/2=i by omega, show (2*i+1)/2=i by omega,
      show 2*l/2=l by omega, show 2*i%2=0 by omega,
      show (2*i+1)%2=1 by omega, show 2*l%2=0 by omega]
    simp only [Nat.add_zero]
  refine splice hn col C (redraw hd f inj col C spec) ?_ noTri ?_
  · intro i
    have h := blue i.val i.isLt
    rw [expand hd i.isLt] at h
    rw [show (2*i.val+2)%8 = 2*(if i.val+1=4 then 0 else i.val+1) by split <;> omega, mk]
    exact h
  · intro large i hi lt
    have h := red large (i-4) (by omega)
    rw [expand hd (show i-4 < n-4 by omega) (fun x => f (d*4+x))] at h
    let l := if i+1=n then 4 else i+1
    rw [show (if i+1=n then 8 else 2*i+2) = 2*l by unfold l; split <;> omega, mk]
    have step : d*4+d*(i-4) = d*i := by rw [← Nat.mul_add, show 4+(i-4)=i by omega]
    have close : d*4+d*(if i-4+1=n-4 then 0 else i-4+1) = d*l := by
      rw [← Nat.mul_add]
      congr 1
      unfold l
      split_ifs <;> omega
    simpa only [← Nat.add_assoc, step, close] using h

-- Extend the injection of a copy to a permutation, providing a labeled
-- copy of its entire complement for the induction hypothesis.
private lemma extend_quad (hd : 2 ≤ d) (hn : 5 ≤ n)
    (col : Finset (Fin (d*n+1)) → Bool) (noTri : ¬ HasCycle (d*n+1) (d+1) 3 col false)
    (blue : HasCycle (d*n+1) (d+1) 4 col false)
    (ih : 5 ≤ n-4 → RamseyProp (d+1) (n-4) 3 (d*(n-4)+1)) :
    HasCycle (d*n+1) (d+1) n col true := by
  obtain ⟨q,iq,cq⟩ := blue
  simp only [Nat.add_sub_cancel] at iq cq
  have size : d*4 + d*(n-4) = d*n := by rw [← Nat.mul_add, show 4+(n-4)=n by omega]
  let first (x : Fin (d*4)) : Fin (d*n+1) := ⟨x.val, by omega⟩
  let last (x : Fin (d*(n-4)+1)) : Fin (d*n+1) := ⟨d*4+x.val, by omega⟩
  have fi : Function.Injective first := fun _ _ eq =>
    Fin.ext (congrArg (@Fin.val (d*n+1)) eq)
  have qi : Function.Injective (fun x : Fin (d*4) => q x.val) :=
    fun x y eq => Fin.ext (iq x.isLt y.isLt eq)
  obtain ⟨σ,act⟩ := Equiv.Perm.exists_extending_pair first _ fi qi
  let e : Fin (d*(n-4)+1) ↪ Fin (d*n+1) :=
    ⟨fun x => σ (last x), fun x y h => Fin.ext (Nat.add_left_cancel
      (show d*4+x.val = d*4+y.val from congrArg Fin.val (σ.injective h)))⟩
  have disj (x : ℕ) (hx : x < d*4) (y : Fin (d*(n-4)+1)) : q x ≠ e y := by
    intro h
    have ee : first ⟨x,hx⟩ = last y := σ.injective ((act ⟨x,hx⟩).trans h)
    have : x = d*4+y.val := congrArg Fin.val ee
    omega
  obtain ⟨t,it,ct⟩ : ∃ t : ℕ → Fin (d*(n-4)+1), Set.InjOn t (Set.Iio (d*(n-4))) ∧
      (9 ≤ n → ∀ i < n-4, col (((range (d+1)).image
        (fun j => t ((i*d+j)%(d*(n-4))))).image e) = true) := by
    by_cases large : 9 ≤ n
    · rcases ih (by omega) (fun s => col (s.image e)) with red|tri
      · obtain ⟨t,it,ct⟩ := red
        simp only [Nat.add_sub_cancel] at it ct
        exact ⟨t,it,fun _ => ct⟩
      · exact (noTri (OMA.R_arxiv_1806_07720_R1.cycle_push e col tri)).elim
    · refine ⟨fun x => ⟨x%(d*(n-4)+1), Nat.mod_lt _ (by omega)⟩, ?_, fun h => (large h).elim⟩
      intro x hx y hy h
      change x < d*(n-4) at hx
      change y < d*(n-4) at hy
      have hv : x%(d*(n-4)+1) = y%(d*(n-4)+1) := congrArg Fin.val h
      rwa [Nat.mod_eq_of_lt (by omega : x < d*(n-4)+1),
        Nat.mod_eq_of_lt (by omega : y < d*(n-4)+1)] at hv
  let f (x : ℕ) := if x < d*4 then q x else e (t (x-d*4))
  refine on_tape hd hn col noTri f ?_ ?_ ?_
  · intro x hx y hy h
    change x < d*n at hx
    change y < d*n at hy
    unfold f at h
    split_ifs at h with hx' hy' hy'
    · exact iq hx' hy' h
    · exact (disj x hx' _ h).elim
    · exact (disj y hy' _ h.symm).elim
    · have hsub : x-d*4 = y-d*4 := it (show x-d*4 < d*(n-4) by omega)
        (show y-d*4 < d*(n-4) by omega) (e.injective h)
      omega
  · intro i hi
    have hf (x : ℕ) : f (x%(d*4)) = q (x%(d*4)) := if_pos (Nat.mod_lt _ (by omega))
    simpa only [hf] using cq i hi
  · intro large i hi
    have hf (x : ℕ) : f (d*4+x) = e (t x) := by simp [f]
    simpa only [hf, image_image, Function.comp_def] using ct large i hi

private lemma triangle_upper (h : H1) (hd : 2 ≤ d) (hn : 5 ≤ n) :
    RamseyProp (d+1) n 3 (d*n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro col
    by_cases blue : HasCycle (d*n+1) (d+1) 3 col false
    · exact Or.inr blue
    left
    rcases h (d+1) n (by omega) hn col with red|quad
    · exact red
    · exact extend_quad hd hn col blue quad (fun h5 => ih (n-4) (by omega) h5)

theorem main : H1 → H2 → OMA.R_arxiv_1806_07720_R1_H2_R2.H3 := by
  intro h4 h5 k n m hk hm hmn exc
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have hd : 2 ≤ d := by omega
  refine ⟨?_,fun N hN => sharp hd (by omega) (by omega) hN⟩
  rcases (show m=3 ∨ m=4 ∨ 5 ≤ m by omega) with rfl|rfl|hm'
  · exact triangle_upper h4 hd (by omega)
  · exact h4 (d+1) n hk (by omega)
  · exact h5 (d+1) n m hk hm' hmn

end OMA.R_arxiv_1806_07720_R1_H2_R2_H3_R1
