import FormalConjectures.ErdosProblems.«1066»

open Filter Finset
open scoped BigOperators EuclideanGeometry

private structure Coord where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ

private def rC : ℚ := 449437 / 466874
private def rS : ℚ := -1670439 / 3268118

private def b1 : Fin 16 → Coord × Coord := ![
  ⟨⟨0,0,0,0⟩,⟨0,0,0,0⟩⟩, ⟨⟨0,0,0,0⟩,⟨-1,0,0,0⟩⟩, ⟨⟨0,1/2,0,0⟩,⟨-1/2,0,0,0⟩⟩, ⟨⟨0,1/2,0,0⟩,⟨-3/2,0,0,0⟩⟩,
  ⟨⟨0,0,0,0⟩,⟨1,0,0,0⟩⟩, ⟨⟨0,1/2,0,0⟩,⟨1/2,0,0,0⟩⟩, ⟨⟨0,1/2,0,0⟩,⟨3/2,0,0,0⟩⟩,
  ⟨⟨10/101,100/101,0,0⟩,⟨-102/101,-10/101,0,0⟩⟩, ⟨⟨-10/101,100/101,0,0⟩,⟨-201/101,-10/101,0,0⟩⟩,
  ⟨⟨0,299/202,0,0⟩,⟨-3/2,-20/101,0,0⟩⟩,
  ⟨⟨1397/3737,15241/22422,-3296/3737,-438/3737⟩,⟨14507/7474,219/3737,2794/3737,4030/11211⟩⟩,
  ⟨⟨1027/3737,9085/11211,367/3737,1178/3737⟩,⟨5422/3737,-589/3737,2054/3737,6959/11211⟩⟩,
  ⟨⟨24/37,100/101,-29/37,20/101⟩,⟨70/37,-10/101,48/37,99/101⟩⟩,
  ⟨⟨3821/3737,13115/11211,367/3737,1178/3737⟩,⟨8718/3737,-151/3737,2054/3737,6959/11211⟩⟩,
  ⟨⟨3451/3737,29159/22422,-3296/3737,-438/3737⟩,⟨13773/7474,-959/3737,2794/3737,4030/11211⟩⟩,
  ⟨⟨48/37,299/202,0,0⟩,⟨169/74,-20/101,0,0⟩⟩]

private def b2 : Fin 16 → Coord × Coord := ![
  ⟨⟨24/37,299/202,0,0⟩,⟨29/74,-20/101,0,0⟩⟩, ⟨⟨36/37,299/202,0,0⟩,⟨99/74,-20/101,0,0⟩⟩,
  ⟨⟨30/37,7299/3737,0,0⟩,⟨32/37,-1346/3737,0,0⟩⟩, ⟨⟨42/37,7299/3737,0,0⟩,⟨67/37,-1346/3737,0,0⟩⟩,
  ⟨⟨12/37,299/202,0,0⟩,⟨-41/74,-20/101,0,0⟩⟩, ⟨⟨18/37,7299/3737,0,0⟩,⟨-3/37,-1346/3737,0,0⟩⟩,
  ⟨⟨6/37,7299/3737,0,0⟩,⟨-38/37,-1346/3737,0,0⟩⟩, ⟨⟨3998/3737,18303/7474,0,0⟩,⟨9829/7474,-1590/3737,0,0⟩⟩,
  ⟨⟨4486/3737,18303/7474,0,0⟩,⟨17239/7474,-1590/3737,0,0⟩⟩, ⟨⟨42/37,11004/3737,0,0⟩,⟨67/37,-1834/3737,0,0⟩⟩,
  ⟨⟨1393/3737,23590/11211,-4024/3737,-850/3737⟩,⟨-5850/3737,-1771/3737,-1574/3737,-3386/11211⟩⟩,
  ⟨⟨1637/3737,51523/22422,-319/3737,362/3737⟩,⟨-7995/7474,-1165/3737,-2062/3737,-7729/11211⟩⟩,
  ⟨⟨24/37,18303/7474,-43/37,-488/3737⟩,⟨-119/74,-1590/3737,-36/37,-3705/3737⟩⟩,
  ⟨⟨3211/3737,58295/22422,-319/3737,362/3737⟩,⟨-16043/7474,-2015/3737,-2062/3737,-7729/11211⟩⟩,
  ⟨⟨3455/3737,31319/11211,-4024/3737,-850/3737⟩,⟨-6169/3737,-1409/3737,-1574/3737,-3386/11211⟩⟩,
  ⟨⟨42/37,11004/3737,0,0⟩,⟨-81/37,-1834/3737,0,0⟩⟩]

private def pOff : Coord × Coord := ⟨⟨42/37,11004/3737,0,0⟩,⟨-7/37,-1834/3737,0,0⟩⟩
private noncomputable def s : ℝ := Real.sqrt 3
private noncomputable def t : ℝ := Real.sqrt ((rC : ℝ) + (rS : ℝ) * s)
private noncomputable def Coord.ev (x : Coord) : ℝ := (x.a : ℝ) + x.b * s + ((x.c : ℝ) + x.d * s) * t
private def Coord.add (x y : Coord) : Coord := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
private def Coord.sub (x y : Coord) : Coord := ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩
private def Coord.mul (x y : Coord) : Coord :=
  let ac := x.c * y.c + 3 * x.d * y.d; let bd := x.c * y.d + x.d * y.c
  ⟨x.a * y.a + 3 * x.b * y.b + ac * rC + 3 * bd * rS, x.a * y.b + x.b * y.a + ac * rS + bd * rC,
   x.a * y.c + 3 * x.b * y.d + x.c * y.a + 3 * x.d * y.b, x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a⟩
private def ltQ (c l u : ℚ) : ℚ := c * if 0 ≤ c then l else u
private def Coord.lo (x : Coord) : ℚ :=
  x.a + ltQ x.b (173205/100000) (173206/100000) + ltQ x.c (27810/100000) (27813/100000) + ltQ x.d (48167/100000) (48174/100000)
private abbrev Pt := Coord × Coord
private def Pt.add (x y : Pt) : Pt := (x.1.add y.1, x.2.add y.2)
private def Pt.dSq (x y : Pt) : Coord := let u := x.1.sub y.1; let v := x.2.sub y.2; (u.mul u).add (v.mul v)
private abbrev Coord.is1 (x : Coord) : Prop := x.a = 1 ∧ x.b = 0 ∧ x.c = 0 ∧ x.d = 0
private def blk (p : Bool) (i : Fin 16) : Pt := if p then b2 i else b1 i
private def eds : List (Fin 16 × Fin 16) :=
  [(0,1),(0,2),(0,4),(0,5),(1,2),(1,3),(2,3),(2,5),(3,7),(3,8),(4,5),(4,6),(5,6),(6,10),(6,11),(7,8),(7,9),(8,9),(10,11),(10,12),(11,12),(12,13),(12,14),(13,14),(13,15),(14,15)]
private abbrev Edge (i j : Fin 16) : Prop := (i, j) ∈ eds ∨ (j, i) ∈ eds
private abbrev Link (i j : Fin 16) : Prop := (i, j) ∈ ([(9,4),(9,6),(15,1),(15,3)] : List (Fin 16 × Fin 16))

private lemma s_bd : (173205 / 100000 : ℝ) ≤ s ∧ s ≤ 173206 / 100000 :=
  ⟨(Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num), (Real.sqrt_le_left (by norm_num)).2 (by norm_num)⟩

private lemma ev_mul (x y : Coord) : (x.mul y).ev = x.ev * y.ev := by
  have hss : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hts : t ^ 2 = (rC : ℝ) + (rS : ℝ) * s := Real.sq_sqrt (by have := s_bd.2; norm_num [rC, rS] at *; linarith)
  have sm (a b c d : ℝ) : (a + b * s) * (c + d * s) = (a * c + 3 * b * d) + (a * d + b * c) * s := by linear_combination b * d * hss
  dsimp only [Coord.mul, Coord.ev]; push_cast; symm
  calc _ = (((x.a : ℝ) + x.b * s) * ((y.a : ℝ) + y.b * s)) + (((x.c : ℝ) + x.d * s) * ((y.c : ℝ) + y.d * s)) * t ^ 2 +
            ((((x.a : ℝ) + x.b * s) * ((y.c : ℝ) + y.d * s)) + (((x.c : ℝ) + x.d * s) * ((y.a : ℝ) + y.b * s))) * t := by ring
    _ = _ := by rw [hts, sm, sm, sm, sm, sm]; ring

private lemma lo_ev (x : Coord) : (x.lo : ℝ) ≤ x.ev := by
  have tmin : (27810 / 100000 : ℝ) ^ 2 ≤ (rC : ℝ) + (rS : ℝ) * s := by have := s_bd.2; norm_num [rC, rS] at *; linarith
  have tmax : (rC : ℝ) + (rS : ℝ) * s ≤ (27813 / 100000 : ℝ) ^ 2 := by have := s_bd.1; norm_num [rC, rS] at *; linarith
  have tbd : (27810 / 100000 : ℝ) ≤ t ∧ t ≤ 27813 / 100000 :=
    ⟨(Real.le_sqrt (by norm_num) ((sq_nonneg _).trans tmin)).2 tmin, (Real.sqrt_le_left (by norm_num)).2 tmax⟩
  have stbd : (48167 / 100000 : ℝ) ≤ s * t ∧ s * t ≤ 48174 / 100000 :=
    ⟨le_trans (by norm_num) (mul_le_mul s_bd.1 tbd.1 (by norm_num) (Real.sqrt_nonneg _)),
     (mul_le_mul s_bd.2 tbd.2 (Real.sqrt_nonneg _) (by norm_num)).trans (by norm_num)⟩
  have ltLe {c l u : ℚ} {z : ℝ} (hl : (l : ℝ) ≤ z) (hu : z ≤ (u : ℝ)) : (ltQ c l u : ℝ) ≤ (c : ℝ) * z := by
    unfold ltQ; split
    · rename_i hc; push_cast; exact mul_le_mul_of_nonneg_left hl (by exact_mod_cast hc)
    · rename_i hc; push_cast; exact mul_le_mul_of_nonpos_left hu (by exact_mod_cast (le_of_lt (lt_of_not_ge hc)))
  unfold Coord.lo Coord.ev; push_cast; rw [add_mul, mul_assoc]
  linarith only [ltLe (c := x.b) (l := 173205/100000) (u := 173206/100000) (by convert s_bd.1 using 1; norm_num) (by convert s_bd.2 using 1; norm_num),
    ltLe (c := x.c) (l := 27810/100000) (u := 27813/100000) (by convert tbd.1 using 1; norm_num) (by convert tbd.2 using 1; norm_num),
    ltLe (c := x.d) (l := 48167/100000) (u := 48174/100000) (by convert stbd.1 using 1; norm_num) (by convert stbd.2 using 1; norm_num)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private lemma cSame (p q : Bool) (i j : Fin 16) (h : (p, i) ≠ (q, j)) : ((blk p i).dSq (blk q j)).is1 ∨ 1 ≤ ((blk p i).dSq (blk q j)).lo := by
  revert h j; cases p <;> cases q <;> fin_cases i <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private lemma cNext (p q : Bool) (i j : Fin 16) : ((blk p i).dSq ((blk q j).add pOff)).is1 ∨ 1 ≤ ((blk p i).dSq ((blk q j).add pOff)).lo := by
  revert j; cases p <;> cases q <;> fin_cases i <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private lemma cEdge (p : Bool) (i j : Fin 16) (h : Edge i j) : ((blk p i).dSq (blk p j)).is1 := by
  revert h j; cases p <;> fin_cases i <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private lemma cLk1 (i j : Fin 16) (h : Link i j) : ((blk false i).dSq (blk true j)).is1 := by revert h j; fin_cases i <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private lemma cLk2 (i j : Fin 16) (h : Link i j) : ((blk true i).dSq ((blk false j).add pOff)).is1 := by revert h j; fin_cases i <;> decide +kernel

private noncomputable def pPt (k : ℕ) (x : Pt) : ℝ² := !₂[x.1.ev + k * pOff.1.ev, x.2.ev + k * pOff.2.ev]
private noncomputable def node (x : ℕ × Fin 16) : ℝ² := pPt (x.1 / 2) (blk (x.1 % 2 == 1) x.2)

private lemma pDist (k l : ℕ) (a b : Pt) : dist (pPt k a) (pPt l b) =
    Real.sqrt ((a.1.ev + k * pOff.1.ev - (b.1.ev + l * pOff.1.ev)) ^ 2 + (a.2.ev + k * pOff.2.ev - (b.2.ev + l * pOff.2.ev)) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [pPt, Real.dist_eq, sq_abs]

private lemma ev_dSq (a b : Pt) : (a.dSq b).ev = (a.1.ev - b.1.ev) ^ 2 + (a.2.ev - b.2.ev) ^ 2 := by
  have ea (x y : Coord) : (x.add y).ev = x.ev + y.ev := by unfold Coord.add Coord.ev; push_cast; ring
  have es (x y : Coord) : (x.sub y).ev = x.ev - y.ev := by unfold Coord.sub Coord.ev; push_cast; ring
  simp [Pt.dSq, ea, ev_mul, es, pow_two]

private lemma node_sep {x y : ℕ × Fin 16} (hne : x ≠ y) : 1 ≤ dist (node x) (node y) := by
  have dCert (c : Coord) (h : c.is1 ∨ 1 ≤ c.lo) : 1 ≤ Real.sqrt c.ev := by
    rcases h with ⟨ha, hb, hc, hd⟩ | h
    · simp [Coord.ev, ha, hb, hc, hd]
    · exact le_trans (by norm_num) (Real.sqrt_le_sqrt ((by exact_mod_cast h : (1 : ℝ) ≤ c.lo).trans (lo_ev c)))
  suffices h : ∀ x y : ℕ × Fin 16, x.1 / 2 ≤ y.1 / 2 → x ≠ y → 1 ≤ dist (node x) (node y) by
    rcases le_total (x.1 / 2) (y.1 / 2) with hxy | hyx
    · exact h x y hxy hne
    · rw [dist_comm]; exact h y x hyx hne.symm
  intro x y hxy hne'; unfold node
  by_cases h0 : x.1 / 2 = y.1 / 2
  · rw [h0, pDist, show ((blk (x.1 % 2 == 1) x.2).1.ev + (y.1 / 2 : ℕ) * pOff.1.ev - ((blk (y.1 % 2 == 1) y.2).1.ev + (y.1 / 2 : ℕ) * pOff.1.ev)) ^ 2 +
      ((blk (x.1 % 2 == 1) x.2).2.ev + (y.1 / 2 : ℕ) * pOff.2.ev - ((blk (y.1 % 2 == 1) y.2).2.ev + (y.1 / 2 : ℕ) * pOff.2.ev)) ^ 2 =
      ((blk (x.1 % 2 == 1) x.2).dSq (blk (y.1 % 2 == 1) y.2)).ev by rw [ev_dSq]; ring]
    refine dCert _ (cSame _ _ _ _ fun h => hne' (Prod.ext ?_ (Prod.mk.inj h).2))
    have hp := congrArg Prod.fst h
    have : x.1 % 2 = y.1 % 2 := by
      by_contra hh; rcases (show x.1 % 2 = 0 ∧ y.1 % 2 = 1 ∨ x.1 % 2 = 1 ∧ y.1 % 2 = 0 by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
    omega
  by_cases h1 : x.1 / 2 + 1 = y.1 / 2
  · rw [← h1, pDist]
    have ea (u v : Coord) : (u.add v).ev = u.ev + v.ev := by unfold Coord.add Coord.ev; push_cast; ring
    rw [show ((blk (x.1 % 2 == 1) x.2).1.ev + (x.1 / 2 : ℕ) * pOff.1.ev - ((blk (y.1 % 2 == 1) y.2).1.ev + ((x.1 / 2 + 1 : ℕ) : ℝ) * pOff.1.ev)) ^ 2 +
      ((blk (x.1 % 2 == 1) x.2).2.ev + (x.1 / 2 : ℕ) * pOff.2.ev - ((blk (y.1 % 2 == 1) y.2).2.ev + ((x.1 / 2 + 1 : ℕ) : ℝ) * pOff.2.ev)) ^ 2 =
      ((blk (x.1 % 2 == 1) x.2).dSq ((blk (y.1 % 2 == 1) y.2).add pOff)).ev by rw [ev_dSq]; simp only [Pt.add, ea, Nat.cast_add, Nat.cast_one]; ring]
    exact dCert _ (cNext _ _ _ _)
  · rw [pDist]
    have hL : 0 ≤ (blk (y.1 % 2 == 1) y.2).1.ev :=
      (by exact_mod_cast (by decide +kernel : ∀ (b : Bool) (i : Fin 16), (0 : ℚ) ≤ (blk b i).1.lo) _ _ : (0 : ℝ) ≤ _).trans (lo_ev _)
    have hR : (blk (x.1 % 2 == 1) x.2).1.ev ≤ 7 := by
      let u : Coord := (⟨7,0,0,0⟩ : Coord).sub (blk (x.1 % 2 == 1) x.2).1
      have hu : (0 : ℝ) ≤ u.ev := (by exact_mod_cast (by decide +kernel : ∀ (b : Bool) (i : Fin 16), (0 : ℚ) ≤ ((⟨7,0,0,0⟩ : Coord).sub (blk b i).1).lo) _ _ : (0 : ℝ) ≤ _).trans (lo_ev u)
      have es : u.ev = 7 - (blk (x.1 % 2 == 1) x.2).1.ev := by unfold u Coord.sub Coord.ev; push_cast; ring
      linarith
    have hP : (6 : ℝ) ≤ pOff.1.ev := (by exact_mod_cast (by decide +kernel : (6 : ℚ) ≤ pOff.1.lo) : (6 : ℝ) ≤ _).trans (lo_ev _)
    have hd : (2 : ℝ) ≤ (y.1 / 2 : ℕ) - (x.1 / 2 : ℕ) := by
      have : ((x.1 / 2 : ℕ) : ℝ) + 2 ≤ (y.1 / 2 : ℕ) := by exact_mod_cast (by omega : x.1 / 2 + 2 ≤ y.1 / 2)
      linarith
    have hgap : (12 : ℝ) ≤ ((y.1 / 2 : ℕ) - (x.1 / 2 : ℕ)) * pOff.1.ev := le_trans (by norm_num) (mul_le_mul hd hP (by norm_num) (by linarith))
    have hx : (blk (x.1 % 2 == 1) x.2).1.ev + (x.1 / 2 : ℕ) * pOff.1.ev - ((blk (y.1 % 2 == 1) y.2).1.ev + (y.1 / 2 : ℕ) * pOff.1.ev) ≤ -1 := by nlinarith only [hgap, hR, hL]
    refine (Real.le_sqrt (by norm_num) (by positivity)).2 ?_
    nlinarith only [sq_nonneg ((blk (x.1 % 2 == 1) x.2).1.ev + (x.1 / 2 : ℕ) * pOff.1.ev - ((blk (y.1 % 2 == 1) y.2).1.ev + (y.1 / 2 : ℕ) * pOff.1.ev) + 1),
      sq_nonneg ((blk (x.1 % 2 == 1) x.2).2.ev + (x.1 / 2 : ℕ) * pOff.2.ev - ((blk (y.1 % 2 == 1) y.2).2.ev + (y.1 / 2 : ℕ) * pOff.2.ev)), hx]

private def grp (i : Fin 16) : Fin 6 := ⟨if i = 0 then 0 else 1 + (i.val - 1) / 3, by split <;> omega⟩
private def cGrp (i : Fin 16) : Fin 4 := ⟨if i.val < 7 then 0 else 1 + (i.val - 7) / 3, by split <;> omega⟩
private abbrev Clean (S : Finset (Fin 16)) : Prop := ∀ i ∈ S, ∀ j ∈ S, ¬Edge i j

private lemma next_blk {S T : Finset (Fin 16)} (hS : Clean S) (hT : Clean T) (hc : S.card = 6)
    (hl : ∀ i ∈ S, ∀ j ∈ T, ¬Link i j) : T.card ≤ 4 := by
  have gInj : Set.InjOn grp S := fun i hi j hj hij => by_contra fun hne => hS i hi j hj (by clear hi hj; revert hij hne j; fin_cases i <;> decide +kernel)
  have fg (i : Fin 6) : ∃ j ∈ S, grp j = i := by
    have hall : S.image grp = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_image_of_injOn gInj, hc]; simp)
    exact mem_image.mp (hall ▸ mem_univ i)
  have frc {w : Fin 16} (hw : w ∈ S) (i : Fin 16) (j : Fin 6) (hf : ∀ v : Fin 16, grp v = j → v ≠ i → Edge w v) : i ∈ S := by
    obtain ⟨v, hv, he⟩ := fg j; by_contra hn; exact hS w hw v hv (hf v he fun h => hn (h ▸ hv))
  obtain ⟨v0, hv0, hgv0⟩ := fg 0
  have h0 : (0 : Fin 16) ∈ S := (by decide +kernel : ∀ v : Fin 16, grp v = 0 → v = 0) v0 hgv0 ▸ hv0
  have h9 : 9 ∈ S := frc (frc h0 3 1 (by decide +kernel)) 9 3 (by decide +kernel)
  have h15 : 15 ∈ S := frc (frc (frc h0 6 2 (by decide +kernel)) 12 4 (by decide +kernel)) 15 5 (by decide +kernel)
  have ha {i : Fin 16} (hi : i ∈ T) : i ≠ 1 ∧ i ≠ 3 ∧ i ≠ 4 ∧ i ≠ 6 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
    · exact hl 15 h15 1 hi (by decide +kernel)
    · exact hl 15 h15 3 hi (by decide +kernel)
    · exact hl 9 h9 4 hi (by decide +kernel)
    · exact hl 9 h9 6 hi (by decide +kernel)
  have hinj : Set.InjOn cGrp T := fun i hi j hj heq => by_contra fun hne =>
    hT i hi j hj ((by revert heq hne; have := ha hi; have := ha hj; revert this; have := ha hi; revert this; fin_cases i <;> fin_cases j <;> decide +kernel : Edge i j))
  have h := card_le_univ (T.image cGrp); rw [card_image_of_injOn hinj] at h; simpa using h

theorem OMA.solution : type_of% @Erdos1066.erdos_1066.variants.pach_toth := by
  classical
  have cntNodes (k : ℕ) : Erdos1066.g (16 * k) ≤ 5 * k + 1 := by
    have nInj : Function.Injective node := fun x y hxy => by_contra fun h => by have := node_sep h; rw [hxy, dist_self] at this; norm_num at this
    let F : Finset (ℕ × Fin 16) := (range k).product univ
    let f : (ℕ × Fin 16) ↪ ℝ² := ⟨node, nInj⟩
    let X : Finset ℝ² := F.map f
    have hX : X.card = 16 * k := by simp [X, F, Nat.mul_comm]
    have hg := Erdos1066.g_le X fun _ hx _ hy hne => by
      obtain ⟨_, _, rfl⟩ := mem_map.mp hx; obtain ⟨_, _, rfl⟩ := mem_map.mp hy; exact node_sep fun h => hne (congrArg f h)
    rw [hX] at hg; refine hg.trans ?_
    let G := SimpleGraph.UnitDistancePlaneGraph (X : Set ℝ²)
    obtain ⟨M, hM⟩ := G.maximumIndepSet_exists
    have hMc := G.maximumIndepSet_card_eq_indepNum M hM
    let e : {x // x ∈ F} ≃ {y // y ∈ (X : Set ℝ²)} := Equiv.ofBijective (fun x => ⟨f x.val, mem_map.mpr ⟨x.val, x.property, rfl⟩⟩)
      ⟨fun _ _ h => Subtype.ext (nInj (congrArg Subtype.val h)), fun y => by obtain ⟨x, hx, hy⟩ := mem_map.mp y.property; exact ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩
    let S : Finset (ℕ × Fin 16) := (M.map e.symm.toEmbedding).map (Function.Embedding.subtype (· ∈ F))
    have hne {x y : ℕ × Fin 16} (hx : x ∈ S) (hy : y ∈ S) : dist (node x) (node y) ≠ 1 := fun hd => by
      obtain ⟨z1, hz1, rfl⟩ := mem_map.mp hx; obtain ⟨v, hv, hvz⟩ := mem_map.mp hz1
      obtain ⟨z2, hz2, rfl⟩ := mem_map.mp hy; obtain ⟨w, hw, hwz⟩ := mem_map.mp hz2
      have hvx : v.val = node z1.val := by
        have : e z1 = v := by simpa using (congrArg e hvz).symm
        rw [← this]; rfl
      have hwy : w.val = node z2.val := by
        have : e z2 = w := by simpa using (congrArg e hwz).symm
        rw [← this]; rfl
      have hvw : v ≠ w := fun h => by
        have := congrArg Subtype.val h; rw [hvx, hwy] at this
        change dist (node z1.val) (node z2.val) = 1 at hd
        rw [this, dist_self] at hd; norm_num at hd
      exact hM.isIndepSet hv hw hvw (show dist v.val w.val = 1 by simpa [hvx, hwy] using hd)
    let sl (i : ℕ) : Finset (Fin 16) := univ.filter fun j => (i, j) ∈ S
    have ev1 {c : Coord} (h : c.is1) : c.ev = 1 := by rcases h with ⟨ha, hb, hc, hd⟩; simp [Coord.ev, ha, hb, hc, hd]
    have hc (i : ℕ) : Clean (sl i) := fun a ha b hb hab => hne (mem_filter.mp ha).2 (mem_filter.mp hb).2 (by
      unfold node; rw [pDist, show ((blk (i % 2 == 1) a).1.ev + (i / 2 : ℕ) * pOff.1.ev - ((blk (i % 2 == 1) b).1.ev + (i / 2 : ℕ) * pOff.1.ev)) ^ 2 +
        ((blk (i % 2 == 1) a).2.ev + (i / 2 : ℕ) * pOff.2.ev - ((blk (i % 2 == 1) b).2.ev + (i / 2 : ℕ) * pOff.2.ev)) ^ 2 =
        ((blk (i % 2 == 1) a).dSq (blk (i % 2 == 1) b)).ev by rw [ev_dSq]; ring, ev1 (cEdge _ _ _ hab)]; norm_num)
    have hl (i : ℕ) : ∀ a ∈ sl i, ∀ b ∈ sl (i + 1), ¬Link a b := fun a ha b hb hab => hne (mem_filter.mp ha).2 (mem_filter.mp hb).2 (by
      unfold node; dsimp only
      rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with h0 | h1
      · have h' : (i + 1) / 2 = i / 2 := by omega
        have h'' : (i + 1) % 2 = 1 := by omega
        simp only [h0, h'', h', show ((0 : ℕ) == 1) = false from rfl, beq_self_eq_true]
        rw [pDist, show ((blk false a).1.ev + (i / 2 : ℕ) * pOff.1.ev - ((blk true b).1.ev + (i / 2 : ℕ) * pOff.1.ev)) ^ 2 +
          ((blk false a).2.ev + (i / 2 : ℕ) * pOff.2.ev - ((blk true b).2.ev + (i / 2 : ℕ) * pOff.2.ev)) ^ 2 =
          ((blk false a).dSq (blk true b)).ev by rw [ev_dSq]; ring, ev1 (cLk1 _ _ hab)]; norm_num
      · have h' : (i + 1) / 2 = i / 2 + 1 := by omega
        have h'' : (i + 1) % 2 = 0 := by omega
        have ea (u v : Coord) : (u.add v).ev = u.ev + v.ev := by unfold Coord.add Coord.ev; push_cast; ring
        simp only [h1, h'', h', show ((0 : ℕ) == 1) = false from rfl, beq_self_eq_true]
        rw [pDist, show ((blk true a).1.ev + (i / 2 : ℕ) * pOff.1.ev - ((blk false b).1.ev + ((i / 2 + 1 : ℕ) : ℝ) * pOff.1.ev)) ^ 2 +
          ((blk true a).2.ev + (i / 2 : ℕ) * pOff.2.ev - ((blk false b).2.ev + ((i / 2 + 1 : ℕ) : ℝ) * pOff.2.ev)) ^ 2 =
          ((blk true a).dSq ((blk false b).add pOff)).ev by rw [ev_dSq]; simp only [Pt.add, ea, Nat.cast_add, Nat.cast_one]; ring, ev1 (cLk2 _ _ hab)]; norm_num)
    have h6 (i : ℕ) : (sl i).card ≤ 6 := by
      have gInj : Set.InjOn grp (sl i) := fun a ha b hb hij => by_contra fun hne => hc i a ha b hb (by clear ha hb; revert hij hne b; fin_cases a <;> decide +kernel)
      have h := card_le_univ ((sl i).image grp); rw [card_image_of_injOn gInj] at h; simpa using h
    have hsum : ∀ m, ∑ i ∈ range m, (sl i).card ≤ 5 * m + if (sl (m - 1)).card = 6 then 1 else 0 := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [sum_range_succ]; cases m with
        | zero => simp only [range_zero, sum_empty, zero_add, Nat.succ_sub_one]; have := h6 0; split <;> omega
        | succ q =>
          simp only [Nat.succ_sub_one] at ih ⊢
          by_cases hp : (sl q).card = 6
          · have := next_blk (hc q) (hc (q + 1)) hp (hl q); rw [if_pos hp] at ih; split <;> omega
          · have := h6 (q + 1); rw [if_neg hp] at ih; split <;> omega
    have hSc : S.card = ∑ i ∈ range k, (sl i).card := by
      rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := range k) fun x hx => by
        obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hx; exact (mem_product.mp z.property).1]
      refine sum_congr rfl fun i _ => ?_
      have hf : S.filter (fun x => x.1 = i) = (sl i).map ⟨(i, ·), fun _ _ h => (Prod.mk.inj h).2⟩ := by
        ext ⟨a, b⟩; simp only [mem_filter, Finset.mem_map, sl, mem_univ, true_and]
        exact ⟨fun ⟨hm, ha⟩ => ⟨b, ha ▸ hm, by subst ha; rfl⟩, fun ⟨_, hm, h⟩ => by cases h; exact ⟨hm, rfl⟩⟩
      rw [hf, card_map]
    change G.indepNum ≤ _; rw [← hMc, show M.card = S.card by simp [S], hSc]
    have := hsum k; split at this <;> omega
  intro ε hε; refine Filter.frequently_atTop.mpr fun a => ?_
  obtain ⟨B, hB⟩ := exists_nat_gt (1 / ε); let k := max a B
  refine ⟨16 * k, by dsimp [k]; have := le_max_left a B; omega, ?_⟩
  have hBk : (B : ℝ) ≤ k := by exact_mod_cast le_max_right a B
  have hmain : (Erdos1066.g (16 * k) : ℝ) ≤ 5 * k + 1 := by exact_mod_cast cntNodes k
  have he := (div_lt_iff₀ hε).mp hB
  have hk : (0 : ℝ) ≤ k := by positivity
  push_cast; nlinarith only [hmain, he, mul_nonneg hε.le (sub_nonneg.mpr hBk), mul_nonneg hε.le hk]
