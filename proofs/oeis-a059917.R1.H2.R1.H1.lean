import OMAReductions.R_oeis_a059917_R1_H2_R1

/-! Finite compositeness certificates for the base-three generalized Fermat numbers.
The divisors are from Wilfrid Keller's GFN3 factor table,
http://www.prothsearch.com/GFN03.html.  At index 12, a Fermat witness works
without exhibiting any factor. -/

namespace GeneralizedFermatCertificates
open OMA.S_oeis_a059917

private def residue (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % p
  | fuel+1, x, e =>
    let r := residue p fuel (x*x%p) (e/2)
    if e%2=1 then (x*r)%p else r

private theorem residue_correct (p : ℕ) : ∀ (f x e : ℕ), e<2^f →
    (residue p f x e : ZMod p) = (x : ZMod p)^e
  | 0, _, e, h => by
    have ez : e=0 := by simpa using h
    simp [ez,residue]
  | f+1, x, e, h => by
    have half : e/2<2^f := by rw [pow_succ] at h; omega
    have ih := residue_correct p f (x*x%p) (e/2) half
    have square : (((x*x)%p:ℕ):ZMod p) = (x:ZMod p)^2 := by simp [sq]
    rw [square,←pow_mul] at ih
    simp only [residue]
    split_ifs with odd
    · rw [ZMod.natCast_mod,Nat.cast_mul,ih,←pow_succ']
      congr 1; omega
    · rw [ih]; congr 1; omega

private theorem fermat_witness {p x f : ℕ} (h : p-1<2^f) (cop : ¬p∣x)
    (bad : residue p f x (p-1) % p ≠ 1 % p) : ¬p.Prime := by
  intro prime
  let _ : Fact p.Prime := ⟨prime⟩
  have nz : (x : ZMod p)≠0 := by simpa [ZMod.natCast_eq_zero_iff] using cop
  have one := (residue_correct p f x _ h).trans (ZMod.pow_card_sub_one_eq_one nz)
  apply bad
  exact (ZMod.natCast_eq_natCast_iff' _ 1 p).mp (by simpa using one)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem twelve_composite : ¬(a 12).Prime := by
  apply fermat_witness (x:=2) (f:=6493)
  all_goals decide +kernel

private theorem factor_witness {p d : ℕ} (dpos : 2≤d) (sm : d<p) (vd : p%d=0) : ¬p.Prime :=
  Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero vd) dpos sm

theorem composite_through_sixteen (n : ℕ) (lo : 11<n) (hi : n≤16) : ¬(a n).Prime := by
  interval_cases n
  · exact twelve_composite
  · apply factor_witness (d:=8468256208273409) <;> decide +kernel
  · apply factor_witness (d:=7814629721992554719390301061121) <;> decide +kernel
  · apply factor_witness (d:=65537) <;> decide +kernel
  · apply factor_witness (d:=33033842491392559808513) <;> decide +kernel

private theorem small_factor {n d : ℕ} (minD : 2≤d) (proper : d<a n)
    (check : (residue (2*d) (n+1) 3 (2^n)+1)%(2*d)=0) : ¬(a n).Prime := by
  have fuel : 2^n<2^(n+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have cast := residue_correct (2*d) (n+1) 3 (2^n) fuel
  have mod : (residue (2*d) (n+1) 3 (2^n)+1) ≡ (3^(2^n)+1) [MOD 2*d] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
    simpa only [Nat.cast_ofNat] using congrArg (fun t : ZMod (2*d) => t+1) cast
  change _ % (2*d) = _ % (2*d) at mod
  have div : 2*d ∣ 3^(2^n)+1 := Nat.dvd_of_mod_eq_zero (mod.symm.trans check)
  obtain ⟨j,eq⟩ := div
  apply Nat.not_prime_of_dvd_of_lt ?_ minD proper
  refine ⟨j,?_⟩
  simp [a,eq,Nat.mul_assoc]

private theorem sequence_mono : Monotone a := by
  intro n m le
  apply Nat.div_le_div_right
  exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) le)) 1

/-- Each row gives the index, odd coefficient, and power of two of one divisor minus one. -/
def factorRows : List (ℕ × ℕ × ℕ) := [
  (13, 516861340837, 14), (14, 238483573058854819317330965, 15), (15, 1, 16), (16, 252028217250004271, 17),
  (19, 13, 20), (21, 37, 22), (22, 61076760680057, 23), (26, 3, 30),
  (28, 23, 29), (29, 9, 33), (30, 24799147997, 31), (31, 135, 35),
  (32, 3, 36), (33, 115347853, 34), (34, 1469, 35), (35, 76159543, 36),
  (36, 3315, 38), (38, 3, 41), (39, 21, 41), (44, 443, 45),
  (45, 57, 48), (47, 97151685, 49), (49, 7, 50), (50, 16783810689, 54),
  (51, 99, 53), (54, 5, 55), (56, 615, 59), (60, 1905, 62),
  (61, 9, 63), (63, 3, 66), (64, 9, 67), (72, 201, 75),
  (73, 1947709, 74), (79, 9, 81), (80, 11, 81), (82, 117567, 84),
  (83, 469440927, 87), (90, 2366505, 92), (91, 235, 92), (92, 29384505, 95),
  (93, 2663196348259, 94), (94, 2241, 96), (95, 2263, 96), (98, 14111766939, 103),
  (99, 30305062127283, 101), (100, 328541, 101), (103, 61860195, 106), (104, 119538173405, 105),
  (105, 124553523214551, 107), (108, 106891441318403, 109), (111, 60745365, 114), (116, 33198657177, 118),
  (123, 163, 124), (125, 84669, 130), (126, 5, 127), (127, 519699, 130),
  (128, 50145, 130), (132, 12782163, 134), (137, 11122564455, 140), (139, 31, 140),
  (141, 76749043726701, 144), (146, 31336461, 149), (149, 75079457257, 150), (152, 508336533, 154),
  (155, 5835, 157), (158, 9, 162), (160, 3393037925, 161), (161, 75, 163),
  (162, 92560439737997, 163), (170, 2980463489373, 172), (176, 24310928907, 179), (177, 2051006549061, 179),
  (181, 370291543969, 182), (184, 2630170577217, 187), (185, 27828987, 191), (186, 326129, 187),
  (187, 3, 189), (190, 1240333475, 191), (198, 3, 201), (199, 427, 200),
  (201, 1084036041, 204), (207, 3, 209), (208, 3369, 213), (212, 1167341, 213),
  (222, 4113881, 223), (224, 3898862307125, 225), (232, 2515572397965, 234), (241, 535, 242),
  (245, 58059, 247), (249, 25010828781, 252), (266, 17, 267), (268, 184305, 270),
  (271, 3, 276), (283, 164849476663, 284), (297, 124695315, 299), (298, 25034546000811, 304),
  (310, 115573355, 311), (319, 7, 320), (329, 1152919924747, 330), (346, 21982025, 347),
  (350, 30305, 351), (354, 9583505, 355), (359, 367, 360), (369, 6625540885, 370),
  (370, 45, 372), (376, 13687828181915, 377), (392, 281, 393), (394, 78827793, 396),
  (397, 91213027, 398), (398, 15046781640035, 399), (403, 3, 408), (409, 1235204234973, 413),
  (435, 3, 438), (444, 15501, 447), (446, 4364271, 448), (463, 19107, 466),
  (468, 76414911, 472), (481, 348825127, 482), (485, 61889977879, 486), (505, 3285226827, 510),
  (513, 9323145, 517), (518, 24171, 521), (531, 3, 534), (544, 58545599, 545),
  (545, 16956681, 547), (559, 131651739, 565), (577, 223687, 578), (588, 574893281, 589),
  (602, 2544993, 606), (688, 159, 690), (710, 89, 711), (720, 2437679, 721),
  (792, 183, 794), (837, 69, 842), (838, 1191557127, 840), (839, 66913, 840),
  (849, 5127, 852), (896, 15, 900), (897, 499, 898), (899, 33459, 901),
  (930, 2750449451, 931), (931, 669, 933), (947, 57571, 948), (979, 17488947759, 981),
  (999, 13, 1000), (1006, 7088511, 1008), (1019, 2949, 1021)]

/-- Each of these 147 indices between 13 and 1019 has an explicit proper divisor. -/
theorem composite_at_factor_rows {n : ℕ} (h : n ∈ factorRows.map Prod.fst) : ¬ (a n).Prime := by
  obtain ⟨⟨i,k,r⟩,mem,rfl⟩ := List.mem_map.mp h
  let test (z : ℕ × ℕ × ℕ) : Bool :=
    let d := z.2.1*2^z.2.2+1
    decide (12≤z.1 ∧ 2≤d ∧ d<a 12 ∧ (residue (2*d) (z.1+1) 3 (2^z.1)+1)%(2*d)=0)
  have verified : factorRows.all test = true := by decide +kernel
  have v := List.all_eq_true.mp verified _ mem
  simp only [test,decide_eq_true_eq] at v
  exact small_factor v.2.1 (v.2.2.1.trans_le (sequence_mono v.1)) v.2.2.2

theorem factor_row_count : (factorRows.map Prod.fst).toFinset.card = 147 := by decide +kernel

end GeneralizedFermatCertificates

theorem OMA.solution : OMA.R_oeis_a059917_R1_H2_R1.H1 := by
  intro n hn
  rcases List.mem_cons.mp hn with heq | hrow
  · exact heq ▸ GeneralizedFermatCertificates.twelve_composite
  · exact GeneralizedFermatCertificates.composite_at_factor_rows hrow
