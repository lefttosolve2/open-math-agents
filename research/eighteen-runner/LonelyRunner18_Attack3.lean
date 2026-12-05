import Mathlib

/- Eighteen-runner attack 3. Standalone exact arithmetic certificates.
   The lattice/vertex argument in the accompanying explanation is not
   formalized by these certificates. No prime gate is asserted closed.
   Mohit Dutta, assisted by ChatGPT GPT-6.2.
   Flag framework: J. Allikvere, arXiv:2609.02604v2.
-/

namespace LonelyRunner18Attack3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000

def gridBad (m a v : ℕ) : Bool :=
  decide (18 * min ((a*v)%m) (m-(a*v)%m) < m)

def smallCoverOK (p : ℕ) (xs : List ℕ) : Bool :=
  decide (18 < p ∧ xs.length ≤ 15 ∧ xs.Nodup) &&
  xs.all (fun v => decide (0 < v ∧ v < p)) &&
  (List.range p).all (fun a => xs.any (gridBad p a))

-- Exact certificates for the 57 obstruction primes; these are covers,
-- NOT proofs of nondivisibility or counterexamples to the conjecture.
theorem cover_19 : smallCoverOK 19 [1, 2, 3, 4, 5, 6, 7, 8, 9] = true := by
  decide +kernel

theorem cover_23 : smallCoverOK 23 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] = true := by
  decide +kernel

theorem cover_29 : smallCoverOK 29 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] = true := by
  decide +kernel

theorem cover_31 : smallCoverOK 31 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] = true := by
  decide +kernel

theorem cover_37 : smallCoverOK 37 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] = true := by
  decide +kernel

theorem cover_41 : smallCoverOK 41 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] = true := by
  decide +kernel

theorem cover_43 : smallCoverOK 43 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] = true := by
  decide +kernel

theorem cover_47 : smallCoverOK 47 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] = true := by
  decide +kernel

theorem cover_53 : smallCoverOK 53 [1, 4, 6, 7, 8, 10, 13, 15, 17, 18, 21, 22, 24, 25] = true := by
  decide +kernel

theorem cover_59 : smallCoverOK 59 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] = true := by
  decide +kernel

theorem cover_61 : smallCoverOK 61 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] = true := by
  decide +kernel

theorem cover_67 : smallCoverOK 67 [1, 2, 5, 6, 7, 11, 12, 14, 15, 16, 18, 20, 25, 28, 29] = true := by
  decide +kernel

theorem cover_71 : smallCoverOK 71 [1, 6, 10, 12, 16, 18, 19, 20, 21, 22, 25, 26, 28, 31] = true := by
  decide +kernel

theorem cover_73 : smallCoverOK 73 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] = true := by
  decide +kernel

theorem cover_79 : smallCoverOK 79 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] = true := by
  decide +kernel

theorem cover_83 : smallCoverOK 83 [1, 3, 6, 10, 16, 18, 25, 26, 28, 34, 35, 37, 38, 39] = true := by
  decide +kernel

theorem cover_89 : smallCoverOK 89 [1, 6, 10, 15, 16, 18, 19, 20, 26, 27, 28, 33, 34, 39, 41] = true := by
  decide +kernel

theorem cover_97 : smallCoverOK 97 [1, 4, 10, 15, 18, 28, 32, 34, 35, 36, 37, 38, 42, 44, 45] = true := by
  decide +kernel

theorem cover_101 : smallCoverOK 101 [1, 10, 12, 15, 16, 17, 19, 22, 27, 28, 29, 31, 40, 46, 49] = true := by
  decide +kernel

theorem cover_103 : smallCoverOK 103 [1, 6, 9, 10, 13, 14, 16, 18, 19, 22, 29, 31, 43, 46] = true := by
  decide +kernel

theorem cover_107 : smallCoverOK 107 [1, 7, 10, 12, 13, 16, 18, 21, 23, 34, 37, 44, 45, 49] = true := by
  decide +kernel

theorem cover_109 : smallCoverOK 109 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] = true := by
  decide +kernel

theorem cover_113 : smallCoverOK 113 [1, 12, 20, 24, 29, 31, 34, 35, 38, 46, 47, 49, 50, 54] = true := by
  decide +kernel

theorem cover_127 : smallCoverOK 127 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] = true := by
  decide +kernel

theorem cover_131 : smallCoverOK 131 [1, 9, 13, 14, 17, 20, 21, 22, 30, 31, 41, 48, 52, 63, 64] = true := by
  decide +kernel

theorem cover_137 : smallCoverOK 137 [1, 10, 12, 17, 31, 32, 38, 49, 52, 55, 56, 58, 59, 63, 65] = true := by
  decide +kernel

theorem cover_139 : smallCoverOK 139 [1, 9, 14, 15, 22, 24, 25, 31, 40, 42, 48, 49, 51, 53, 58] = true := by
  decide +kernel

theorem cover_149 : smallCoverOK 149 [1, 9, 10, 14, 23, 24, 32, 38, 39, 44, 49, 58, 59, 67, 68] = true := by
  decide +kernel

theorem cover_151 : smallCoverOK 151 [1, 2, 9, 14, 16, 22, 25, 30, 34, 35, 56, 57, 59, 72, 73] = true := by
  decide +kernel

theorem cover_157 : smallCoverOK 157 [1, 3, 7, 10, 16, 22, 34, 36, 45, 46, 57, 58, 61, 63, 66] = true := by
  decide +kernel

theorem cover_163 : smallCoverOK 163 [1, 10, 17, 19, 24, 28, 38, 39, 44, 46, 58, 59, 61, 63, 68] = true := by
  decide +kernel

theorem cover_167 : smallCoverOK 167 [1, 6, 19, 28, 35, 45, 49, 50, 52, 61, 64, 68, 72, 80, 81] = true := by
  decide +kernel

theorem cover_173 : smallCoverOK 173 [1, 12, 14, 17, 26, 37, 40, 41, 46, 54, 55, 75, 77, 79] = true := by
  decide +kernel

theorem cover_179 : smallCoverOK 179 [1, 10, 13, 14, 17, 22, 23, 24, 38, 59, 61, 63, 67, 74, 79] = true := by
  decide +kernel

theorem cover_181 : smallCoverOK 181 [1, 12, 15, 16, 23, 25, 33, 42, 49, 65, 66, 67, 81, 85, 86] = true := by
  decide +kernel

theorem cover_191 : smallCoverOK 191 [1, 12, 40, 41, 44, 45, 49, 53, 54, 58, 63, 67, 78, 84, 89] = true := by
  decide +kernel

theorem cover_193 : smallCoverOK 193 [1, 5, 12, 21, 29, 36, 41, 53, 71, 74, 75, 76, 77, 80, 92] = true := by
  decide +kernel

theorem cover_197 : smallCoverOK 197 [1, 6, 9, 10, 26, 32, 35, 40, 44, 61, 63, 72, 82, 85, 90] = true := by
  decide +kernel

theorem cover_199 : smallCoverOK 199 [1, 7, 8, 9, 11, 13, 23, 30, 43, 50, 63, 76, 87, 91] = true := by
  decide +kernel

theorem cover_211 : smallCoverOK 211 [1, 18, 26, 32, 33, 35, 41, 65, 76, 87, 96, 97, 98, 100, 102] = true := by
  decide +kernel

theorem cover_223 : smallCoverOK 223 [1, 5, 8, 9, 13, 14, 17, 19, 30, 33, 47, 52, 87, 90, 96] = true := by
  decide +kernel

theorem cover_227 : smallCoverOK 227 [1, 12, 18, 25, 33, 35, 40, 41, 47, 66, 71, 79, 81, 106, 112] = true := by
  decide +kernel

theorem cover_229 : smallCoverOK 229 [1, 13, 14, 33, 40, 54, 57, 73, 79, 87, 93, 94, 96, 106, 107] = true := by
  decide +kernel

theorem cover_233 : smallCoverOK 233 [1, 5, 12, 13, 14, 17, 44, 49, 62, 64, 75, 90, 95, 103, 111] = true := by
  decide +kernel

theorem cover_239 : smallCoverOK 239 [1, 12, 14, 16, 17, 29, 33, 39, 45, 50, 62, 69, 83, 95, 107] = true := by
  decide +kernel

theorem cover_241 : smallCoverOK 241 [1, 14, 15, 16, 17, 22, 29, 31, 36, 58, 89, 94, 97, 109, 111] = true := by
  decide +kernel

theorem cover_251 : smallCoverOK 251 [1, 3, 10, 14, 16, 23, 29, 37, 47, 54, 66, 71, 75, 79, 95] = true := by
  decide +kernel

theorem cover_257 : smallCoverOK 257 [1, 13, 15, 16, 21, 34, 49, 72, 73, 81, 100, 105, 112, 121, 124] = true := by
  decide +kernel

theorem cover_263 : smallCoverOK 263 [1, 4, 9, 25, 26, 34, 35, 43, 58, 77, 80, 83, 84, 91, 115] = true := by
  decide +kernel

theorem cover_269 : smallCoverOK 269 [1, 11, 15, 16, 29, 50, 65, 80, 84, 85, 93, 104, 117, 125, 128] = true := by
  decide +kernel

theorem cover_271 : smallCoverOK 271 [1, 15, 16, 17, 33, 47, 50, 51, 70, 85, 90, 95, 111, 115, 126] = true := by
  decide +kernel

theorem cover_277 : smallCoverOK 277 [1, 22, 42, 52, 60, 85, 86, 99, 103, 107, 114, 115, 118, 120, 131] = true := by
  decide +kernel

theorem cover_283 : smallCoverOK 283 [1, 30, 31, 34, 36, 61, 63, 64, 65, 66, 67, 101, 124, 125, 127] = true := by
  decide +kernel

theorem cover_307 : smallCoverOK 307 [1, 25, 26, 46, 48, 57, 83, 93, 98, 117, 118, 119, 127, 140, 143] = true := by
  decide +kernel

theorem cover_317 : smallCoverOK 317 [1, 15, 22, 23, 27, 28, 34, 47, 48, 50, 103, 122, 123, 148, 152] = true := by
  decide +kernel

theorem cover_331 : smallCoverOK 331 [1, 4, 6, 7, 9, 10, 11, 13, 16, 17, 19, 23, 28, 98, 151] = true := by
  decide +kernel

theorem cover_367 : smallCoverOK 367 [1, 10, 15, 27, 39, 66, 69, 76, 83, 84, 96, 106, 144, 145, 159] = true := by
  decide +kernel

theorem gridBad_scale (p l a c : ℕ) (hl : 0 < l)
    (h : gridBad p a c = true) :
    gridBad (p*l) a (l*c) = true := by
  simp only [gridBad, decide_eq_true_eq] at h ⊢
  have he : (a*(l*c))%(p*l) = l*((a*c)%p) := by
    rw [show a*(l*c) = l*(a*c) by ring,
      show p*l = l*p by ring, Nat.mul_mod_mul_left]
  rw [he, show p*l-l*((a*c)%p) = l*(p-(a*c)%p) by
    rw [mul_comm p l, Nat.mul_sub_left_distrib]]
  rcases le_total ((a*c)%p) (p-(a*c)%p) with hh|hh
  · rw [min_eq_left hh] at h
    rw [min_eq_left (Nat.mul_le_mul_left l hh)]
    calc
      18*(l*((a*c)%p)) = l*(18*((a*c)%p)) := by ring
      _ < l*p := mul_lt_mul_of_pos_left h hl
      _ = p*l := by ring
  · rw [min_eq_right hh] at h
    rw [min_eq_right (Nat.mul_le_mul_left l hh)]
    calc
      18*(l*(p-(a*c)%p)) = l*(18*(p-(a*c)%p)) := by ring
      _ < l*p := mul_lt_mul_of_pos_left h hl
      _ = p*l := by ring

-- Flag tail computations: indices 0..15 represent squared GS lengths.
def B (j : ℕ) : ℚ := (2*(j:ℚ)/(18*(18-(j:ℚ))))^2
def c (i : ℕ) : ℚ := B (i+1)-B i
def w (i : ℕ) : ℚ := ((3:ℚ)/4)^i
def inds (a b : ℕ) : List ℕ := List.range' a (b-a)
def W (a b : ℕ) : ℚ := ((inds a b).map w).sum

-- kind 0: all endpoints tight, kind 1: last endpoint omitted,
-- kind 2: penultimate endpoint omitted (last two blocks).
def tailEntry (cap : ℚ) (a b kind i : ℕ) : ℚ :=
  let zlast := cap / w 15
  if kind = 0 then (B 16-B a)/W a 16*w i
  else if kind = 1 then zlast*w i
  else if i < b then (B 16-B a-zlast*W b 16)/W a b*w i
  else zlast*w i

def tailValid (cap : ℚ) (a b kind : ℕ) : Bool :=
  let t := tailEntry cap a b kind
  let ii := inds a 16
  decide (t 15 ≤ cap) &&
  ii.all (fun i => decide (0 < t i ∧ B (i+1) ≤ B a +
    ((inds a (i+1)).map t).sum)) &&
  (inds a 15).all (fun i => decide ((3:ℚ)/4*t i ≤ t (i+1)))

def tailOK (cap ratio : ℚ) (a b kind : ℕ) : Bool :=
  !(tailValid cap a b kind) ||
    decide (ratio * ((inds a 16).map c).prod ≤
      ((inds a 16).map (tailEntry cap a b kind)).prod)

def allTails (cap ratio : ℚ) : Bool :=
  (List.range 16).all (fun a =>
    tailOK cap ratio a 16 0 && tailOK cap ratio a 16 1 &&
    (inds (a+1) 16).all (fun b => tailOK cap ratio a b 2))

theorem cap_one_third_tail_certificate :
    allTails (1/3) (14283/10829) = true := by
  decide +kernel

theorem cap_one_fourth_tail_certificate :
    allTails (1/4) (26973/13481) = true := by
  decide +kernel

-- Adaptive rational intervals for the improved shape estimate.
-- For u in [a/D,b/D], the following integer inequality proves
-- Q(u)^255 * (Q(u)+32*u^2)^17 > 1270^17*u^32.
def shapeCells : List (ℕ × ℕ) := [
  (0,1562),
  (1562,2343),
  (2343,3125),
  (3125,3515),
  (3515,3906),
  (3906,4296),
  (4296,4491),
  (4491,4687),
  (4687,4882),
  (4882,4979),
  (4979,5077),
  (5077,5174),
  (5174,5272),
  (5272,5321),
  (5321,5370),
  (5370,5419),
  (5419,5468),
  (5468,5516),
  (5516,5565),
  (5565,5614),
  (5614,5663),
  (5663,5712),
  (5712,5736),
  (5736,5761),
  (5761,5785),
  (5785,5810),
  (5810,5834),
  (5834,5859),
  (5859,5883),
  (5883,5907),
  (5907,5931),
  (5931,5956),
  (5956,5980),
  (5980,6005),
  (6005,6029),
  (6029,6054),
  (6054,6078),
  (6078,6103),
  (6103,6127),
  (6127,6139),
  (6139,6152),
  (6152,6164),
  (6164,6176),
  (6176,6188),
  (6188,6201),
  (6201,6213),
  (6213,6225),
  (6225,6237),
  (6237,6250),
  (6250,6262),
  (6262,6274),
  (6274,6286),
  (6286,6298),
  (6298,6310),
  (6310,6322),
  (6322,6334),
  (6334,6347),
  (6347,6359),
  (6359,6371),
  (6371,6383),
  (6383,6396),
  (6396,6408),
  (6408,6420),
  (6420,6432),
  (6432,6445),
  (6445,6469),
  (6469,6493),
  (6493,6517),
  (6517,6542),
  (6542,6566),
  (6566,6591),
  (6591,6615),
  (6615,6640),
  (6640,6664),
  (6664,6688),
  (6688,6712),
  (6712,6737),
  (6737,6761),
  (6761,6786),
  (6786,6810),
  (6810,6835),
  (6835,6859),
  (6859,6884),
  (6884,6908),
  (6908,6933),
  (6933,6982),
  (6982,7031),
  (7031,7079),
  (7079,7128),
  (7128,7177),
  (7177,7226),
  (7226,7274),
  (7274,7323),
  (7323,7421),
  (7421,7518),
  (7518,7616),
  (7616,7714),
  (7714,7812),
  (7812,8007),
  (8007,8202),
  (8202,8397),
  (8397,8593),
  (8593,8984),
  (8984,9375),
  (9375,10156),
  (10156,10937),
  (10937,12500),
  (12500,15625),
  (15625,18750),
  (18750,25000),
  (25000,50000),
  (50000,100000)
]
def shapeCellOK (ab : ℕ × ℕ) : Bool :=
  let D : ℕ := 100000
  let a := ab.1
  let b := ab.2
  let Q := D^2 + 2*a*D-a^2
  decide (a < b ∧ b ≤ D ∧
    Q^255*(Q+32*a^2)^17 > 1270^17*b^32*D^512)

-- Chunk the expensive exact comparisons so each proof is small.
theorem shape_chunk_0 : ((shapeCells.drop 0).take 8).all shapeCellOK = true := by
  decide +kernel

theorem shape_chunk_1 : ((shapeCells.drop 8).take 8).all shapeCellOK = true := by
  decide +kernel

theorem shape_chunk_2 : ((shapeCells.drop 16).take 8).all shapeCellOK = true := by
  decide +kernel

theorem shape_chunk_3 : ((shapeCells.drop 24).take 8).all shapeCellOK = true := by
  decide +kernel

theorem shape_chunk_4 : ((shapeCells.drop 32).take 8).all shapeCellOK = true := by
  decide +kernel

theorem shape_chunk_5 : ((shapeCells.drop 40).take 8).all shapeCellOK = true := by
  decide +kernel

theorem shape_chunk_6 : ((shapeCells.drop 48).take 8).all shapeCellOK = true := by
  decide +kernel

theorem shape_chunk_7 : ((shapeCells.drop 56).take 8).all shapeCellOK = true := by
  decide +kernel

theorem shape_chunk_8 : ((shapeCells.drop 64).take 8).all shapeCellOK = true := by
  decide +kernel

theorem shape_chunk_9 : ((shapeCells.drop 72).take 8).all shapeCellOK = true := by
  decide +kernel

theorem shape_chunk_10 : ((shapeCells.drop 80).take 8).all shapeCellOK = true := by
  decide +kernel

theorem shape_chunk_11 : ((shapeCells.drop 88).take 8).all shapeCellOK = true := by
  decide +kernel

theorem shape_chunk_12 : ((shapeCells.drop 96).take 8).all shapeCellOK = true := by
  decide +kernel

theorem shape_chunk_13 : ((shapeCells.drop 104).take 8).all shapeCellOK = true := by
  decide +kernel

theorem shape_partition_certificate :
    (shapeCells.head!).1 = 0 ∧ (shapeCells.getLast!).2 = 100000 ∧
    (shapeCells.zip (shapeCells.drop 1)).all
      (fun ab => decide (ab.1.2 = ab.2.1)) = true := by
  decide +kernel

-- Exact integer thresholds, conditional on the analytic flag and shape
-- inequalities. For P positive, (K*ratio*1270)^17 P^2 < 1 implies
-- P < the displayed power of 10 by monotonicity.
def KN : ℕ := 12284840569
def KD : ℕ := 1891874009617192087541004654473009185161216000000

theorem budget_298_certificate :
    (KN*14283*1270)^17 * (10:ℕ)^596 > (KD*10829)^17 := by
  decide +kernel

theorem budget_296_certificate :
    (KN*26973*1270)^17 * (10:ℕ)^592 > (KD*13481)^17 := by
  decide +kernel

end LonelyRunner18Attack3

#print axioms LonelyRunner18Attack3.cover_19
#print axioms LonelyRunner18Attack3.gridBad_scale
#print axioms LonelyRunner18Attack3.cap_one_third_tail_certificate
#print axioms LonelyRunner18Attack3.cap_one_fourth_tail_certificate
#print axioms LonelyRunner18Attack3.shape_chunk_0
#print axioms LonelyRunner18Attack3.shape_partition_certificate
#print axioms LonelyRunner18Attack3.budget_298_certificate
#print axioms LonelyRunner18Attack3.budget_296_certificate
