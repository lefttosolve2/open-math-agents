import OMAStatements.S_oeis_a243230

/-!
Group continuations by the previous value and the number of earlier equal
steps. A finite table gives the coefficients of five exponential bases.
The verifier checks the tables' difference and boundary equations by exact
polynomial arithmetic. Telescoping then recovers the counting recursion.
-/

namespace OMA.IsoscentCounting
open OMA.S_oeis_a243230
open PowerSeries

private abbrev limit : ℕ := 4

private structure RatData where
  num : List ℤ
  den : List ℤ

private abbrev Monomial := ℕ × ℕ × List ℤ

private structure TableData where
  den : List ℤ
  terms : List Monomial
  sums : List Monomial

private def betaData : ℕ → RatData
  | 0 => ⟨[1], [1]⟩
  | 1 => ⟨[1], [1, -1]⟩
  | 2 => ⟨[1, -1, -1], [1, -3, 2]⟩
  | 3 => ⟨[1, -4, 2, 6, -3, -3], [1, -7, 17, -16, 3, 2]⟩
  | 4 => ⟨[1, -11, 44, -65, -32, 184, -92, -157, 118, 63, -39, -15], [1, -15, 94, -317, 611, -638, 252, 100, -74, -39, 19, 6]⟩
  | _ => ⟨[1], [1]⟩

private def alphaData : ℕ → RatData
  | 0 => ⟨[1], [1, -1]⟩
  | 1 => ⟨[1, -1, -1], [1, -2]⟩
  | 2 => ⟨[1, -3, 0, 3], [1, -4, 3, 1]⟩
  | 3 => ⟨[1, -7, 14, -1, -19, 8, 5], [1, -8, 21, -18, -3, 5, 3]⟩
  | 4 => ⟨[1, -15, 90, -267, 359, 5, -570, 444, 183, -231, -83, 64, 21], [1, -16, 105, -361, 676, -606, 68, 192, 83, -157, -44, 45, 15]⟩
  | _ => ⟨[1], [1]⟩

private def data : ℕ → ℕ → TableData
  | 0, 0 => ⟨[1, -1],
      [(0, 0, [1])],
      [(0, 0, [1, -1])]⟩
  | 1, 0 => ⟨[1, -2, 1],
      [(0, 0, [-1]), (0, 1, [0, -1])],
      [(0, 1, [0, -1, 1])]⟩
  | 1, 1 => ⟨[1, -3, 2],
      [(0, 0, [1, -1])],
      [(0, 0, [1, -2])]⟩
  | 2, 0 => ⟨[2, -6, 6, -2],
      [(0, 0, [0, 2]), (0, 1, [0, 2, 1]), (0, 2, [0, 0, 1])],
      [(0, 1, [0, 0, 1, -1]), (0, 2, [0, 0, 1, -1])]⟩
  | 2, 1 => ⟨[1, -7, 18, -19, 3, 8, -4],
      [(0, 0, [-1, 3, -1, -4, 3, 1, -1]), (0, 1, [0, -1, 4, -6, 3, 1, -1]), (1, 0, [0, -1, 4, -4, -1, 2])],
      [(0, 0, [0, -1, 5, -7, 0, 4]), (0, 1, [0, -1, 5, -9, 6, 1, -2]), (1, 0, [0, -1, 5, -7, 0, 4])]⟩
  | 2, 2 => ⟨[1, -7, 17, -16, 3, 2],
      [(0, 0, [1, -4, 4, 1, -2])],
      [(0, 0, [1, -5, 6, 2, -4, -1])]⟩
  | 3, 0 => ⟨[6, -24, 36, -24, 6],
      [(0, 0, [0, 0, -6]), (0, 1, [0, 0, -9, -2]), (0, 2, [0, 0, -3, -3]), (0, 3, [0, 0, 0, -1])],
      [(0, 1, [0, 0, 0, -2, 2]), (0, 2, [0, 0, 0, -3, 3]), (0, 3, [0, 0, 0, -1, 1])]⟩
  | 3, 1 => ⟨[2, -22, 100, -236, 284, -96, -158, 178, -28, -40, 16],
      [(0, 0, [0, 4, -24, 52, -38, -26, 56, -16, -20, 12, 2, -2]), (0, 1, [0, 2, -11, 21, -5, -41, 57, -9, -32, 18, 3, -3]), (0, 2, [0, 0, 1, -7, 21, -33, 25, -1, -12, 6, 1, -1]), (1, 0, [0, 2, -11, 15, 17, -53, 19, 33, -20, -6, 4]), (1, 1, [0, 0, 2, -14, 38, -46, 12, 26, -20, -2, 4]), (2, 0, [0, 0, 1, -7, 17, -13, -9, 15, 0, -4])],
      [(0, 0, [0, 0, 2, -16, 46, -48, -14, 52, -8, -16]), (0, 1, [0, 0, 3, -22, 65, -94, 51, 34, -56, 12, 9, -2]), (0, 2, [0, 0, 1, -8, 27, -48, 43, -8, -18, 12, 1, -2]), (1, 0, [0, 0, 3, -24, 69, -72, -21, 78, -12, -24]), (1, 1, [0, 0, 2, -16, 50, -72, 32, 34, -38, 0, 8]), (2, 0, [0, 0, 1, -8, 23, -24, -7, 26, -4, -8])]⟩
  | 3, 2 => ⟨[1, -17, 125, -516, 1287, -1890, 1266, 539, -1717, 1167, -116, -177, 36, 12],
      [(0, 0, [-1, 11, -45, 64, 97, -490, 653, -120, -560, 523, -48, -132, 48]), (0, 1, [0, -1, 13, -73, 227, -409, 376, -11, -347, 309, -39, -81, 40, -4]), (1, 0, [0, -2, 26, -140, 394, -575, 262, 418, -642, 200, 152, -96, -3, 6])],
      [(0, 0, [0, -2, 28, -162, 488, -757, 357, 624, -945, 201, 337, -137, -48, 12, 3]), (0, 1, [0, -1, 14, -84, 277, -524, 494, 15, -527, 429, 14, -161, 45, 11, -2]), (1, 0, [0, -2, 28, -162, 488, -757, 357, 624, -945, 201, 337, -137, -48, 12, 3])]⟩
  | 3, 3 => ⟨[1, -15, 94, -317, 611, -638, 252, 100, -74, -39, 19, 6],
      [(0, 0, [1, -11, 47, -92, 56, 78, -128, 19, 51, -15, -6])],
      [(0, 0, [1, -12, 55, -112, 60, 128, -170, -29, 99, 12, -24, -9])]⟩
  | 4, 0 => ⟨[24, -120, 240, -240, 120, -24],
      [(0, 0, [0, 0, 0, 24]), (0, 1, [0, 0, 0, 44, 6]), (0, 2, [0, 0, 0, 24, 11]), (0, 3, [0, 0, 0, 4, 6]), (0, 4, [0, 0, 0, 0, 1])],
      [(0, 1, [0, 0, 0, 0, 6, -6]), (0, 2, [0, 0, 0, 0, 11, -11]), (0, 3, [0, 0, 0, 0, 6, -6]), (0, 4, [0, 0, 0, 0, 1, -1])]⟩
  | 4, 1 => ⟨[6, -90, 588, -2166, 4806, -6096, 2778, 3546, -6108, 2454, 1674, -1824, 240, 288, -96],
      [(0, 0, [0, 0, -18, 150, -510, 864, -600, -336, 972, -588, -204, 432, -120, -96, 54, 6, -6]), (0, 1, [0, 0, -15, 127, -460, 885, -801, -186, 1209, -933, -255, 708, -198, -180, 99, 11, -11]), (0, 2, [0, 0, -3, 24, -78, 108, 42, -396, 591, -258, -291, 402, -93, -102, 54, 6, -6]), (0, 3, [0, 0, 0, -1, 10, -45, 117, -186, 168, -45, -72, 78, -15, -18, 9, 1, -1]), (1, 0, [0, 0, -15, 133, -454, 663, -75, -954, 891, 253, -688, 135, 197, -80, -18, 12]), (1, 1, [0, 0, -6, 48, -138, 102, 336, -891, 663, 357, -819, 240, 255, -144, -21, 18]), (1, 2, [0, 0, 0, -3, 30, -129, 303, -393, 201, 150, -273, 93, 66, -48, -3, 6]), (2, 0, [0, 0, -3, 24, -60, -6, 270, -387, -30, 429, -177, -165, 93, 24, -12]), (2, 1, [0, 0, 0, -3, 30, -123, 255, -240, -30, 267, -162, -63, 81, 0, -12]), (3, 0, [0, 0, 0, -1, 10, -39, 69, -33, -63, 80, 7, -42, 4, 8])],
      [(0, 0, [0, 0, 0, -6, 66, -288, 594, -432, -414, 822, -96, -432, 96, 96]), (0, 1, [0, 0, 0, -11, 103, -408, 873, -1002, 309, 741, -954, 189, 333, -171, -12, 14, -4]), (0, 2, [0, 0, 0, -6, 60, -264, 660, -981, 744, 69, -696, 531, -6, -174, 54, 15, -6]), (0, 3, [0, 0, 0, -1, 11, -54, 153, -267, 273, -108, -90, 132, -39, -27, 18, 1, -2]), (1, 0, [0, 0, 0, -11, 121, -528, 1089, -792, -759, 1507, -176, -792, 176, 176]), (1, 1, [0, 0, 0, -12, 126, -552, 1266, -1461, 300, 1263, -1266, -12, 537, -129, -72, 12]), (1, 2, [0, 0, 0, -3, 33, -156, 405, -594, 393, 141, -432, 207, 87, -93, 0, 12]), (2, 0, [0, 0, 0, -6, 66, -288, 594, -432, -414, 822, -96, -432, 96, 96]), (2, 1, [0, 0, 0, -3, 33, -150, 351, -399, 51, 378, -318, -57, 150, -12, -24]), (3, 0, [0, 0, 0, -1, 11, -48, 99, -72, -69, 137, -16, -72, 16, 16])]⟩
  | 4, 2 => ⟨[2, -56, 718, -5564, 28916, -105346, 271126, -475144, 482576, -17996, -775360, 1162256, -580548, -448284, 835170, -367736, -158242, 211940, -40308, -30282, 10830, 2268, -792, -144],
      [(0, 0, [0, 6, -128, 1226, -6886, 24646, -55890, 67810, 10882, -195078, 317294, -142956, -257106, 448292, -189596, -186368, 253496, -65434, -65076, 49836, -4470, -6588, 2232, -144]), (0, 1, [0, 2, -41, 373, -1932, 5882, -8167, -11417, 83660, -194592, 224933, -36503, -289629, 421189, -173616, -181184, 261581, -83887, -61428, 58550, -9651, -7085, 3350, -380, -8]), (0, 2, [0, 0, 1, -23, 244, -1574, 6839, -20863, 44774, -64126, 48025, 18539, -93563, 101601, -26488, -53480, 61821, -16613, -15800, 14050, -2459, -1663, 898, -148, 8]), (1, 0, [0, 4, -82, 728, -3546, 9358, -6576, -42752, 168186, -281436, 161193, 252653, -573825, 355829, 195545, -423371, 171201, 99989, -107923, 13299, 17751, -5901, -711, 369, 18]), (1, 1, [0, 0, 4, -92, 964, -6056, 25178, -71684, 137510, -158008, 42222, 189082, -327632, 187876, 103112, -227780, 105856, 43014, -61690, 13788, 8406, -4376, 114, 216, -24]), (2, 0, [0, 0, 4, -92, 952, -5816, 23036, -60528, 100532, -79504, -53719, 215487, -211765, 1123, 181691, -138381, -13157, 65437, -21271, -9987, 6153, 345, -567, 9, 18])],
      [(0, 0, [0, 0, 6, -142, 1510, -9464, 38366, -102782, 172610, -132992, -112632, 407238, -377070, -49480, 388042, -250484, -75448, 150318, -28744, -32740, 12408, 3162, -1680, -144, 126, 18]), (0, 1, [0, 0, 5, -116, 1231, -7871, 33511, -98492, 197501, -244455, 96285, 253744, -514872, 352037, 118321, -381687, 212287, 61948, -118361, 30775, 17473, -9890, 21, 679, -58, -16]), (0, 2, [0, 0, 1, -24, 265, -1775, 7989, -25180, 55651, -81659, 61709, 27280, -129348, 136891, -25673, -87089, 87957, -12776, -31607, 19963, 431, -4110, 1031, 125, -56, 4]), (1, 0, [0, 0, 10, -238, 2546, -16060, 65570, -177146, 301046, -239136, -182571, 702092, -667004, -68065, 669546, -442343, -127470, 262583, -48776, -59115, 21072, 6405, -2754, -387, 171, 27]), (1, 1, [0, 0, 4, -96, 1048, -6848, 29562, -87218, 172946, -204648, 55264, 258768, -449526, 241758, 182120, -341388, 125784, 99490, -97056, 5298, 21204, -5310, -1714, 516, 54, -12]), (2, 0, [0, 0, 4, -96, 1036, -6596, 27204, -74364, 128436, -106144, -69939, 294854, -289934, -18585, 281504, -191859, -52022, 112265, -20032, -26375, 8664, 3243, -1074, -243, 45, 9])]⟩
  | 4, 3 => ⟨[1, -37, 637, -6766, 49539, -264369, 1058739, -3219301, 7396644, -12469130, 14090575, -7050143, -7702484, 19541358, -17547499, 4554292, 5172798, -4197200, -780355, 1917303, -191245, -531508, 99789, 110329, -17106, -17074, 605, 1428, 180],
      [(0, 0, [-1, 29, -377, 2850, -13346, 35478, -14592, -300315, 1389955, -3366301, 4731072, -2452506, -4379006, 10565606, -8573195, -1082254, 8216694, -5980613, -413733, 2831917, -1098935, -403465, 329337, 16282, -42461, -1092, 2652, 320]), (0, 1, [0, -1, 32, -476, 4356, -27327, 123742, -413423, 1016687, -1771418, 1898580, -345892, -2746108, 4972499, -3551328, -873236, 4014224, -3030958, 6013, 1433260, -785537, -78265, 208668, -42140, -18080, 5555, 753, -168, -12]), (1, 0, [0, -3, 96, -1416, 12732, -77667, 337712, -1065573, 2412169, -3674887, 2862735, 1640740, -7615567, 8931805, -2524798, -5634499, 6890912, -1543820, -2518285, 1738002, 275633, -551535, 14236, 113837, -10379, -13886, 933, 743, 30])],
      [(0, 0, [0, -3, 99, -1503, 13878, -86688, 384524, -1231010, 2802109, -4209050, 2958860, 2823065, -9855594, 10054867, -525871, -9111465, 7770338, 919661, -4624553, 1208005, 1556695, -678631, -412551, 200510, 86513, -31141, -14121, 1889, 1122, 45]), (0, 1, [0, -1, 33, -505, 4742, -30434, 140472, -476046, 1178681, -2038901, 2080004, -30243, -3747354, 5982669, -3338698, -2497069, 5425481, -2688442, -1405835, 2098539, -339345, -589031, 226335, 106433, -55415, -14002, 7239, 966, -255, -18]), (1, 0, [0, -3, 99, -1503, 13878, -86688, 384524, -1231010, 2802109, -4209050, 2958860, 2823065, -9855594, 10054867, -525871, -9111465, 7770338, 919661, -4624553, 1208005, 1556695, -678631, -412551, 200510, 86513, -31141, -14121, 1889, 1122, 45])]⟩
  | 4, 4 => ⟨[1, -31, 439, -3757, 21644, -88379, 261754, -563577, 863837, -885791, 504550, -29227, -104320, -63493, 129823, -4770, -62307, 9807, 20388, -2599, -4643, 6, 555, 90],
      [(0, 0, [1, -26, 303, -2076, 9177, -26753, 48899, -41796, -32671, 134334, -131099, -22086, 149741, -87941, -46598, 61903, 2789, -20479, 229, 4536, 222, -519, -90])],
      [(0, 0, [1, -27, 325, -2285, 10275, -30055, 53547, -38973, -54733, 161636, -114997, -91160, 182517, -19785, -118628, 31336, 64825, -16277, -29645, 5061, 8676, -150, -1260, -225])]⟩
  | _, _ => ⟨[1], [], []⟩

private abbrev PS := PowerSeries ℚ
private abbrev K := FractionRing PS
private noncomputable def emb : PS →+* K := algebraMap _ _
private noncomputable abbrev x : K := emb (X : PS)

private lemma emb_inj : Function.Injective emb := IsFractionRing.injective PS K

private def horner {R : Type*} [Ring R] (x : R) : List ℤ → R
  | [] => 0
  | a::b => (a:R)+x*horner x b

private def num {R : Type*} [Ring R] (x u v : R) : List Monomial → R
  | [] => 0
  | (d,e,p)::ps => horner x p*u^d*v^e + num x u v ps

private lemma map_horner {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (x : R) (p : List ℤ) :
    f (horner x p)=horner (f x) p := by
  induction p <;> simp [horner, *]

private lemma map_num {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (x u v : R)
    (d : List Monomial) : f (num x u v d)=num (f x) (f u) (f v) d := by
  induction d with
  | nil => simp [num]
  | cons a d ih =>
    obtain ⟨m,n,p⟩ := a
    simp [num,map_horner,ih]

private lemma horner_const (l : List ℤ) :
    constantCoeff (horner (X:PS) l) = ((l.headD 0 : ℤ):ℚ) := by
  cases l <;> simp [horner]

private lemma horner_const_ne (l : List ℤ) (h : l.headD 0≠0) :
    constantCoeff (horner (X:PS) l) ≠ 0 := by
  rw [horner_const]
  exact_mod_cast h

private lemma horner_ne (l : List ℤ) (h : l.headD 0≠0) : horner x l≠0 := by
  intro e
  have eq : horner (X:PS) l=0 := emb_inj (by simpa only [map_horner,map_zero] using e)
  exact horner_const_ne l h (by rw [eq,map_zero])

private lemma map_inv (l : List ℤ) (hl : l.headD 0≠0) :
    emb ((horner (X:PS) l)⁻¹)=(horner x l)⁻¹ := by
  rw [←one_div]
  apply (eq_div_iff (horner_ne l hl)).mpr
  rw [←map_horner emb,←map_mul,PowerSeries.inv_mul_cancel _ (horner_const_ne _ hl),map_one]

private lemma beta_ne (n : ℕ) : (betaData n).den.headD 0≠0 := by
  unfold betaData
  split <;> decide

private lemma alpha_ne (n : ℕ) : (alphaData n).den.headD 0≠0 := by
  unfold alphaData
  split <;> decide

private lemma data_ne (j h : ℕ) : (data j h).den.headD 0≠0 := by
  unfold data
  split <;> decide

private noncomputable def beta (h : ℕ) : PS :=
  horner X (betaData h).num * (horner X (betaData h).den)⁻¹

private noncomputable def alpha (h : ℕ) : PS :=
  horner X (alphaData h).num * (horner X (alphaData h).den)⁻¹

private noncomputable def P (j h : ℕ) (u v : PS) : PS :=
  num X u v (data j h).terms * (horner X (data j h).den)⁻¹

private noncomputable def J (j h : ℕ) (u v : PS) : PS :=
  num X u v (data j h).sums * (horner X (data j h).den)⁻¹

private noncomputable def bk (h : ℕ) : K := horner x (betaData h).num / horner x (betaData h).den

private noncomputable def ak (h : ℕ) : K := horner x (alphaData h).num / horner x (alphaData h).den

private noncomputable def pk (j h : ℕ) (u v : K) : K := num x u v (data j h).terms / horner x (data j h).den

private noncomputable def jk (j h : ℕ) (u v : K) : K := num x u v (data j h).sums / horner x (data j h).den

private lemma emb_beta (h : ℕ) : emb (beta h)=bk h := by
  simp only [beta,bk,map_mul,map_horner,map_inv _ (beta_ne h),div_eq_mul_inv]

private lemma emb_alpha (h : ℕ) : emb (alpha h)=ak h := by
  simp only [alpha,ak,map_mul,map_horner,map_inv _ (alpha_ne h),div_eq_mul_inv]

private lemma emb_P (j h : ℕ) (u v : PS) : emb (P j h u v)=pk j h (emb u) (emb v) := by
  simp only [P,pk,map_num,map_mul,map_inv _ (data_ne j h),div_eq_mul_inv]

private lemma emb_J (j h : ℕ) (u v : PS) : emb (J j h u v)=jk j h (emb u) (emb v) := by
  simp only [J,jk,map_num,map_mul,map_inv _ (data_ne j h),div_eq_mul_inv]

private noncomputable def prev (j h : ℕ) (u v : PS) : PS := if j=0 then 0 else J (j-1) h u v
private noncomputable def prevK (j h : ℕ) (u v : K) : K := if j=0 then 0 else jk (j-1) h u v

private lemma emb_prev (j h : ℕ) (u v : PS) : emb (prev j h u v)=prevK j h (emb u) (emb v) := by
  by_cases h' : j=0 <;> simp [prev,prevK,h',emb_J]

private def addL {α : Type*} (a : α → α → α) : List α → List α → List α
  | [], q => q
  | p, [] => p
  | p::ps, q::qs => a p q :: addL a ps qs

private def mulL {α : Type*} (z : α) (a m : α → α → α) : List α → List α → List α
  | [], _ => []
  | c::p, q => addL a (q.map (m c)) (z :: mulL z a m p q)

private noncomputable def evalL {α : Type*} (e : α → K) (z : K) : List α → K
  | [] => 0
  | a::as => e a + z*evalL e z as

private lemma eval_addL {α : Type*} (e : α → K) (a : α → α → α)
    (ha : ∀ p q, e (a p q)=e p+e q) (z : K) (p q : List α) :
    evalL e z (addL a p q)=evalL e z p+evalL e z q := by
  induction p generalizing q with
  | nil => simp [addL,evalL]
  | cons c p ih => cases q <;> simp [addL,evalL,ha,ih] <;> ring

private lemma eval_scaleL {α : Type*} (e : α → K) (m : α → α → α)
    (hm : ∀ p q, e (m p q)=e p*e q) (z : K) (a : α) (p : List α) :
    evalL e z (p.map (m a))=e a*evalL e z p := by
  induction p with
  | nil => simp [evalL]
  | cons c p ih => simp [evalL,hm,ih]; ring

private lemma eval_mulL {α : Type*} (e : α → K) (zero : α) (a m : α → α → α)
    (h0 : e zero=0) (ha : ∀ p q, e (a p q)=e p+e q)
    (hm : ∀ p q, e (m p q)=e p*e q) (z : K) (p q : List α) :
    evalL e z (mulL zero a m p q)=evalL e z p*evalL e z q := by
  induction p with
  | nil => simp [mulL,evalL]
  | cons c p ih =>
    rw [mulL,eval_addL _ _ ha,eval_scaleL _ _ hm,evalL,h0,ih,evalL]
    ring

private def trimL {α : Type*} [DecidableEq α] (z : α) : List α → List α
  | [] => []
  | a::as => let t := trimL z as; if a=z ∧ t=[] then [] else a::t

private lemma eval_trimL {α : Type*} [DecidableEq α] (e : α → K) (z : K) (c : α)
    (hc : e c=0) (p : List α) : evalL e z (trimL c p)=evalL e z p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [trimL]
    split
    · rename_i h
      rcases h with ⟨rfl,h⟩
      rw [h,evalL] at ih
      simp [evalL,hc,←ih]
    · rw [evalL,ih,evalL]

private abbrev Poly := List ℤ
private abbrev Biv := List Poly
private abbrev Triv := List Biv
private abbrev add1 : Poly → Poly → Poly := addL (·+·)
private abbrev mul1 : Poly → Poly → Poly := mulL 0 (·+·) (·*·)
private abbrev add2 : Biv → Biv → Biv := addL add1
private abbrev mul2 : Biv → Biv → Biv := mulL [] add1 mul1
private abbrev add3 : Triv → Triv → Triv := addL add2
private abbrev mul3 : Triv → Triv → Triv := mulL [] add2 mul2

private noncomputable abbrev ev1 := evalL ((↑) : ℤ → K) x
private noncomputable abbrev ev2 (v : K) := evalL ev1 v
private noncomputable abbrev ev3 (u v : K) := evalL (ev2 v) u
private lemma ev1_horner (p : Poly) : ev1 p=horner x p := by induction p <;> simp [evalL,horner, *]
private lemma add1_ok (p q : Poly) : ev1 (add1 p q)=ev1 p+ev1 q :=
  eval_addL _ _ (by simp only [Int.cast_add,implies_true]) _ _ _
private lemma mul1_ok (p q : Poly) : ev1 (mul1 p q)=ev1 p*ev1 q :=
  eval_mulL _ _ _ _ Int.cast_zero (by simp only [Int.cast_add,implies_true])
    (by simp only [Int.cast_mul,implies_true]) _ _ _
private lemma add2_ok (v : K) (p q : Biv) : ev2 v (add2 p q)=ev2 v p+ev2 v q :=
  eval_addL _ _ add1_ok _ _ _
private lemma mul2_ok (v : K) (p q : Biv) : ev2 v (mul2 p q)=ev2 v p*ev2 v q :=
  eval_mulL ev1 ([]:Poly) add1 mul1 rfl add1_ok mul1_ok v p q
private lemma add3_ok (u v : K) (p q : Triv) : ev3 u v (add3 p q)=ev3 u v p+ev3 u v q :=
  eval_addL _ _ (add2_ok v) _ _ _
private lemma mul3_ok (u v : K) (p q : Triv) : ev3 u v (mul3 p q)=ev3 u v p*ev3 u v q :=
  eval_mulL (ev2 v) ([]:Biv) add2 mul2 rfl (add2_ok v) (mul2_ok v) u p q

private def trim3 (p : Triv) : Triv := trimL [] (p.map (fun q => trimL [] (q.map (trimL 0))))
private lemma eval_map (e : α → K) (g : β → α) (h : β → K) (z : K) (p : List β)
    (he : ∀ a, e (g a)=h a) : evalL e z (p.map g)=evalL h z p := by
  induction p <;> simp [evalL, *]
private lemma trim3_ok (u v : K) (p : Triv) : ev3 u v (trim3 p)=ev3 u v p := by
  unfold trim3 ev3
  rw [eval_trimL (ev2 v) u ([]:Biv) rfl]
  apply eval_map
  intro q
  unfold ev2
  rw [eval_trimL ev1 v ([]:Poly) rfl]
  apply eval_map
  intro l
  exact eval_trimL ((↑) : ℤ → K) x 0 Int.cast_zero l

private def cv (p : Poly) : Triv := [[p]]
private lemma ev_cv (u v : K) (p : Poly) : ev3 u v (cv p)=ev1 p := by simp [cv,evalL]

private inductive Expression where
  | scalar (r : RatData) (regular : r.den.headD 0 ≠ 0)
  | U
  | V
  | plus (a b : Expression)
  | times (a b : Expression)
  | minus (a : Expression)

private lemma one_regular : ([1]:Poly).headD 0 ≠ 0 := by decide
private abbrev literal (p : Poly) : Expression := .scalar ⟨p,[1]⟩ one_regular
private abbrev ex0 := literal []
private abbrev ex1 := literal [1]
private abbrev exX := literal [0,1]

private structure Normal where
  num : Triv
  den : Poly

private def normalize : Expression → Normal
  | .scalar r _ => ⟨cv r.num,r.den⟩
  | .U => ⟨[[],[[1]]],[1]⟩
  | .V => ⟨[[[],[1]]],[1]⟩
  | .plus a b =>
    let p := normalize a
    let q := normalize b
    ⟨add3 (mul3 p.num (cv q.den)) (mul3 q.num (cv p.den)),mul1 p.den q.den⟩
  | .times a b =>
    let p := normalize a
    let q := normalize b
    ⟨mul3 p.num q.num,mul1 p.den q.den⟩
  | .minus a =>
    let p := normalize a
    ⟨mul3 (cv [-1]) p.num,p.den⟩

private noncomputable def meaning (u v : K) : Expression → K
  | .scalar r _ => horner x r.num / horner x r.den
  | .U => u
  | .V => v
  | .plus a b => meaning u v a+meaning u v b
  | .times a b => meaning u v a*meaning u v b
  | .minus a => -meaning u v a

private lemma norm_den (e : Expression) : ev1 (normalize e).den≠0 := by
  induction e with
  | scalar r h => exact (ev1_horner _).symm ▸ horner_ne _ h
  | U => simp [normalize,evalL]
  | V => simp [normalize,evalL]
  | plus a b ha hb => simp only [normalize,mul1_ok]; exact mul_ne_zero ha hb
  | times a b ha hb => simp only [normalize,mul1_ok]; exact mul_ne_zero ha hb
  | minus a ha => exact ha

private lemma eval_normal (u v : K) (e : Expression) :
    ev3 u v (normalize e).num/ev1 (normalize e).den=meaning u v e := by
  induction e with
  | scalar r h => simp only [normalize,ev_cv,ev1_horner,meaning]
  | U => simp [normalize,meaning,evalL]
  | V => simp [normalize,meaning,evalL]
  | plus a b ha hb =>
    simp only [normalize,meaning,add3_ok,mul3_ok,ev_cv,mul1_ok,←ha,←hb]
    field_simp [norm_den]
  | times a b ha hb =>
    simp only [normalize,meaning,mul3_ok,mul1_ok,←ha,←hb,mul_div_mul_comm]
  | minus a ha => simp [normalize,meaning,mul3_ok,ev_cv,evalL,←ha,neg_div]

private lemma meaning_zero (u v : K) (e : Expression) (h : trim3 (normalize e).num=[]) :
    meaning u v e=0 := by
  rw [←eval_normal,←trim3_ok,h]
  simp [evalL]

private def epow (e : Expression) : ℕ → Expression
  | 0 => ex1
  | n+1 => .times (epow e n) e

private lemma eval_lit (u v : K) (p : Poly) : meaning u v (literal p)=horner x p := by
  simp [meaning,horner]

private lemma eval_epow (u v : K) (e : Expression) (n : ℕ) :
    meaning u v (epow e n)=(meaning u v e)^n := by
  induction n <;> simp [epow,meaning,eval_lit,horner,pow_succ, *]

private def buildNum (a b : Expression) : List Monomial → Expression
  | [] => ex0
  | (d,e,p)::ps => .plus (.times (.times (literal p) (epow a d)) (epow b e)) (buildNum a b ps)

private lemma eval_buildNum (u v : K) (a b : Expression) (p : List Monomial) :
    meaning u v (buildNum a b p)=num x (meaning u v a) (meaning u v b) p := by
  induction p with
  | nil => simp [buildNum,num,eval_lit,horner]
  | cons hd p ih => obtain ⟨i,j,q⟩ := hd; simp [buildNum,num,meaning,eval_epow,horner,ih]

private abbrev Aex (h : ℕ) : Expression := .scalar (alphaData h) (alpha_ne h)
private abbrev Bex (h : ℕ) : Expression := .scalar (betaData h) (beta_ne h)
private def tex (j h : ℕ) (sums : Bool) (a b : Expression) : Expression :=
    .times (buildNum a b (if sums then (data j h).sums else (data j h).terms))
      (.scalar ⟨[1],(data j h).den⟩ (data_ne j h))

private lemma eval_tex (u v : K) (j h : ℕ) (sums : Bool) (a b : Expression) :
    meaning u v (tex j h sums a b) =
      (if sums then jk else pk) j h (meaning u v a) (meaning u v b) := by
  cases sums <;> simp [tex,eval_buildNum,meaning,horner,jk,pk,div_eq_mul_inv]

private def prevEx (j h : ℕ) (a b : Expression) : Expression :=
    if j=0 then ex0 else tex (j-1) h true a b
private lemma eval_prevEx (u v : K) (j h : ℕ) (a b : Expression) :
    meaning u v (prevEx j h a b)=prevK j h (meaning u v a) (meaning u v b) := by
  by_cases hj : j=0 <;> simp [prevEx,prevK,hj,eval_tex,eval_lit,horner]

private abbrev uSucc : Expression := .plus .U ex1
private abbrev vSucc : Expression := .plus .V ex1

private def diffEx (j h : ℕ) : Expression :=
    .plus (.plus (.times (Aex h) (tex j h true .U vSucc)) (.minus (tex j h true .U .V)))
      (.minus (.times exX (tex j h false .U .V)))

private def updateEx (j h : ℕ) : Expression :=
    .plus (.plus (.plus (tex j h false .U .V)
      (.minus (.times (.times exX (Bex h)) (tex j h false uSucc .V))))
      (.minus (tex j h true .U .V))) (.times (Aex h) (prevEx j h .U vSucc))

private def boundaryEx (j h : ℕ) : Expression :=
    .plus (.plus (tex j h true .U ex0)
      (.minus (if j=0 ∧ h=0 then ex1 else ex0)))
      (.minus (if h=0 then ex0 else .times (Aex (h-1)) (prevEx j (h-1) .U uSucc)))

set_option maxRecDepth 70000 in
set_option maxHeartbeats 9000000 in
private lemma reflect_diff (j h : ℕ) (hj : j≤limit) (hh : h≤limit) :
    trim3 (normalize (diffEx j h)).num=[] := by
  interval_cases j <;> interval_cases h <;> decide +kernel

set_option maxRecDepth 70000 in
set_option maxHeartbeats 9000000 in
private lemma reflect_update (j h : ℕ) (hj : j≤limit) (hh : h≤limit) :
    trim3 (normalize (updateEx j h)).num=[] := by
  interval_cases j <;> interval_cases h <;> decide +kernel

set_option maxRecDepth 70000 in
set_option maxHeartbeats 9000000 in
private lemma reflect_boundary (j h : ℕ) (hj : j≤limit) (hh : h≤limit) :
    trim3 (normalize (boundaryEx j h)).num=[] := by
  interval_cases j <;> interval_cases h <;> decide +kernel

private lemma cert_diff (j h : ℕ) (hj : j≤limit) (hh : h≤limit) (u v : K) :
    ak h*jk j h u (v+1)-jk j h u v=x*pk j h u v := by
  have e := meaning_zero u v (diffEx j h) (reflect_diff j h hj hh)
  simp [diffEx,eval_tex,horner,meaning,ak,sub_eq_add_neg] at e ⊢
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using e)

private lemma cert_update (j h : ℕ) (hj : j≤limit) (hh : h≤limit) (u v : K) :
    pk j h u v=x*bk h*pk j h (u+1) v+jk j h u v-ak h*prevK j h u (v+1) := by
  have e := meaning_zero u v (updateEx j h) (reflect_update j h hj hh)
  simp [updateEx,eval_tex,eval_prevEx,horner,meaning,ak,bk] at e ⊢
  linear_combination e

private lemma cert_boundary (j h : ℕ) (hj : j≤limit) (hh : h≤limit) (u : K) :
    jk j h u 0 = (if j=0 ∧ h=0 then 1 else 0) +
      (if h=0 then 0 else ak (h-1)*prevK j (h-1) u (u+1)) := by
  have e := meaning_zero u 0 (boundaryEx j h) (reflect_boundary j h hj hh)
  by_cases hz : h=0 <;> by_cases hjz : j=0 <;>
    simp [boundaryEx,eval_tex,eval_prevEx,horner,meaning,ak,hz,hjz] at e ⊢ <;>
    linear_combination e
set_option maxHeartbeats 1500000 in
private lemma cert_shift (h : ℕ) (hh : h<limit) : bk (h+1)=bk h*ak h := by
  interval_cases h <;>
    simp only [bk,ak,betaData,alphaData,Nat.reduceAdd]
  all_goals field_simp (disch := (first | apply horner_ne; decide | positivity))
  all_goals simp only [horner,Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,mul_zero,add_zero]
  all_goals ring

private lemma diff (j h : ℕ) (hj : j≤limit) (hh : h≤limit) (u v : PS) :
    alpha h*J j h u (v+1)-J j h u v=X*P j h u v := by
  apply emb_inj
  simp only [map_mul,map_sub,map_add,map_one,emb_P,emb_alpha,emb_J]
  exact cert_diff j h hj hh (emb u) (emb v)

private lemma update (j h : ℕ) (hj : j≤limit) (hh : h≤limit) (u v : PS) :
    P j h u v=X*beta h*P j h (u+1) v+J j h u v-alpha h*prev j h u (v+1) := by
  apply emb_inj
  simp only [map_mul,map_sub,map_add,map_one,emb_P,emb_beta,emb_alpha,emb_J,emb_prev]
  exact cert_update j h hj hh (emb u) (emb v)

private lemma boundary (j h : ℕ) (hj : j≤limit) (hh : h≤limit) (u : PS) :
    J j h u 0=(if j=0 ∧ h=0 then 1 else 0) +
      (if h=0 then 0 else alpha (h-1)*prev j (h-1) u (u+1)) := by
  apply emb_inj
  by_cases e : h=0 <;>
    simpa only [map_mul,map_add,map_zero,map_one,emb_alpha,emb_J,emb_prev,apply_ite,e,if_true,if_false,
      and_true,and_false] using cert_boundary j h hj hh (emb u)

private lemma beta_shift (h : ℕ) (hh : h<limit) : beta (h+1)=beta h*alpha h := by
  apply emb_inj
  simp only [map_mul,emb_beta,emb_alpha]
  exact cert_shift h hh

private lemma beta_zero : beta 0=1 := by simp [beta,betaData,horner]

private lemma prev_last (j : ℕ) (hj : j≤limit) (u v : PS) : prev j limit u v=0 := by
  interval_cases j <;> simp [prev,J,limit,data,num]

private noncomputable def F (j n i : ℕ) : PS :=
  ∑ h ∈ Finset.range (limit+1), beta h^n*alpha h^i*P j h n i

private noncomputable def G (j n i : ℕ) : PS :=
  ∑ h ∈ Finset.range (limit+1), beta h^n*alpha h^i*J j h n i

private noncomputable def prevF (j n i : ℕ) : PS := if j=0 then 0 else F (j-1) n i
private noncomputable def prevG (j n i : ℕ) : PS := if j=0 then 0 else G (j-1) n i

private lemma prevG_sum (j n i : ℕ) :
    prevG j n i = ∑ h ∈ Finset.range (limit+1), beta h^n*alpha h^i*prev j h n i := by
  by_cases h : j=0 <;> simp [prevG,prev,G,h]

private lemma increment (j n i : ℕ) (hj : j≤ limit) :
    G j n (i+1)-G j n i=X*F j n i := by
  rw [G,G,F,←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h hh
  have b : h≤ limit := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
  simp only [Nat.cast_add,Nat.cast_one,pow_succ]
  linear_combination beta h^n*alpha h^i*diff j h hj b n i

private lemma lower (j n i : ℕ) (hj : j≤ limit) :
    X*(∑ k ∈ Finset.range i, F j n k)=G j n i-G j n 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ,mul_add,ih,←increment j n i hj]
    ring

private lemma upper (j n i : ℕ) (hj : j≤ limit) (hi : i≤ n) :
    X*(∑ k ∈ Finset.Ico (i+1) (n+1), prevF j n k) =
      prevG j n (n+1)-prevG j n (i+1) := by
  by_cases h : j=0
  · simp [h,prevF,prevG]
  · simp only [prevF,prevG,if_neg h]
    have e := Finset.sum_range_add_sum_Ico (fun k => F (j-1) n k) (show i+1≤ n+1 by omega)
    have ex := congrArg (X*·) e
    rw [mul_add,lower _ _ _ (by omega),lower _ _ _ (by omega)] at ex
    linear_combination ex

private lemma F_evolve (j n i : ℕ) (hj : j≤ limit) :
    F j n i=X*F j (n+1) i+G j n i-prevG j n (i+1) := by
  simp only [F,G,prevG_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro h hh
  have b : h≤ limit := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
  simp only [Nat.cast_add,Nat.cast_one,pow_succ]
  linear_combination beta h^n*alpha h^i*update j h hj b n i

private lemma G_boundary (j n : ℕ) (hj : j≤ limit) :
    G j n 0=(if j=0 then 1 else 0)+prevG j n (n+1) := by
  calc
    G j n 0 =
        ∑ h ∈ Finset.range (limit+1),
          (if h=0 then (if j=0 then 1 else 0)
            else beta h^n*alpha (h-1)*prev j (h-1) n (n+1)) := by
      simp only [G,pow_zero,mul_one,Nat.cast_zero]
      apply Finset.sum_congr rfl
      intro h hh
      rw [boundary j h hj (Nat.lt_succ_iff.mp (Finset.mem_range.mp hh))]
      by_cases he : h=0 <;> simp [he,beta_zero,mul_assoc]
    _ = (∑ h ∈ Finset.range limit, beta (h+1)^n*alpha h*prev j h n (n+1)) +
        (if j=0 then 1 else 0) := by
      rw [Finset.sum_range_succ']
      simp
    _ = _ := by
      simp only [prevG_sum,Nat.cast_add,Nat.cast_one]
      rw [Finset.sum_range_succ (fun h => beta h^n*alpha h^(n+1)*prev j h n (n+1)) limit,
        prev_last j hj,mul_zero,add_zero,add_comm (a:=(if j=0 then (1:PS) else 0))]
      congr 1
      apply Finset.sum_congr rfl
      intro h hh
      rw [beta_shift h (Finset.mem_range.mp hh),mul_pow,pow_succ]
      ring

private lemma split_terms (j n i : ℕ) (hi : i≤ n) :
    (∑ k ∈ Finset.range (n+1), if i< k then prevF j n k
        else F j (if k=i then n+1 else n) k) =
      F j (n+1) i + (∑ k ∈ Finset.range i, F j n k) +
        ∑ k ∈ Finset.Ico (i+1) (n+1), prevF j n k := by
  have e : (∑ k ∈ Finset.range (n+1), if i< k then prevF j n k
        else F j (if k=i then n+1 else n) k) =
      ∑ k ∈ Finset.range (n+1),
        ((if k=i then F j (n+1) i else 0) + (if k< i then F j n k else 0) +
          (if i< k then prevF j n k else 0)) := by
    apply Finset.sum_congr rfl
    intro k _
    rcases lt_trichotomy i k with h | rfl | h
    · simp [h,ne_of_gt h,not_lt_of_gt h]
    · simp
    · simp [h,ne_of_lt h,not_lt_of_gt h]
  rw [e,Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter,←Finset.sum_filter]
  have h₁ : (Finset.range (n+1)).filter (fun k => k< i)=Finset.range i := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  have h₂ : (Finset.range (n+1)).filter (fun k => i< k)=Finset.Ico (i+1) (n+1) := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
    omega
  rw [h₁,h₂,Finset.sum_filter,Finset.sum_ite_eq']
  simp [Finset.mem_range.mpr (show i< n+1 by omega)]

private lemma F_step (j n i : ℕ) (hj : j≤ limit) (hi : i≤ n) :
    F j n i=(if j=0 then 1 else 0)+X*(∑ k ∈ Finset.range (n+1),
      if i< k then prevF j n k else F j (if k=i then n+1 else n) k) := by
  rw [split_terms j n i hi,mul_add,mul_add,lower _ _ _ hj,upper _ _ _ hj hi]
  linear_combination F_evolve j n i hj + G_boundary j n hj

private lemma coefficients (d j t i : ℕ) (hj : j≤ limit) (hi : i≤ t+1) :
    (PowerSeries.coeff d) (F j (t+1) i)=(ways d i t j:ℚ) := by
  induction d generalizing j t i with
  | zero =>
    rw [F_step j (t+1) i hj hi,ways]
    simp only [map_add,PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul,
      PowerSeries.constantCoeff_X,zero_mul,add_zero]
    split <;> simp
  | succ d ih =>
    rw [F_step j (t+1) i hj hi,ways,←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
    simp only [map_add,PowerSeries.coeff_succ_X_mul,map_sum,Nat.cast_sum]
    have he : (PowerSeries.coeff (d+1)) (if j=0 then (1:PS) else 0)=0 := by
      split <;> simp [PowerSeries.coeff_one]
    rw [he,zero_add]
    apply Finset.sum_congr rfl
    intro k hk
    have h : k≤ t+1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases e : i< k
    · by_cases p : j=0
      · simp [e,p,prevF]
      · simp only [e,p,prevF,if_pos]
        exact ih (j-1) t k (by omega) h
    · by_cases p : k=i
      · simp only [if_neg e,if_pos p]
        exact ih j (t+1) k hj (by omega)
      · simp only [if_neg e,if_neg p]
        exact ih j t k hj h

private noncomputable def series : PS := X*F limit 1 0

private lemma seq_coeff (n : ℕ) : (PowerSeries.coeff n) series=(a n:ℚ) := by
  cases n with
  | zero => simp [series,a,PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [series,PowerSeries.coeff_succ_X_mul,a]
    push_cast
    exact coefficients n limit 0 0 le_rfl (by decide)

private lemma horner_coeff (n : ℕ) (l : List ℤ) :
    (PowerSeries.coeff n) (horner (X:PS) l)=((l[n]?.getD 0:ℤ):ℚ) := by
  induction l generalizing n with
  | nil => simp [horner]
  | cons i l ih =>
    have e : (i:PS)=PowerSeries.C (i:ℚ) := by simp only [map_intCast]
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,horner,map_add,map_mul,
        PowerSeries.constantCoeff_X,zero_mul,add_zero,map_intCast]
      rfl
    | succ n =>
      rw [horner,e,map_add,PowerSeries.coeff_C,if_neg n.succ_ne_zero,zero_add,
        PowerSeries.coeff_succ_X_mul,ih]
      rfl


private def addPoly : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::addPoly p q

private def scalePoly (a : ℤ) := List.map (a * ·)

private def mulPoly : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a::p, q => addPoly (scalePoly a q) (0::mulPoly p q)

private lemma eval_add {R : Type*} [CommRing R] (z : R) (p q : List ℤ) :
    horner z (addPoly p q) = horner z p + horner z q := by
  induction p generalizing q with
  | nil => simp [addPoly,horner]
  | cons a p ih =>
    cases q with
    | nil => simp [addPoly,horner]
    | cons b q => simp [addPoly,horner,ih]; ring

private lemma eval_scale {R : Type*} [CommRing R] (z : R) (c : ℤ) (p : List ℤ) :
    horner z (scalePoly c p) = (c:R)*horner z p := by
  induction p with
  | nil => simp [scalePoly,horner]
  | cons a p ih =>
    simp only [scalePoly,List.map_cons,horner,Int.cast_mul] at ih ⊢
    rw [ih]
    ring

private lemma eval_mul {R : Type*} [CommRing R] (z : R) (p q : List ℤ) :
    horner z (mulPoly p q) = horner z p * horner z q := by
  induction p with
  | nil => simp [mulPoly,horner]
  | cons a p ih =>
    rw [mulPoly,eval_add,eval_scale,horner,ih,horner]
    push_cast
    ring

private def constMono : List Monomial → List ℤ
  | [] => []
  | (_,e,p)::ps => if e=0 then addPoly p (constMono ps) else constMono ps

private lemma eval_constMono (p : List Monomial) : horner x (constMono p) = num x 1 0 p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    obtain ⟨d,e,q⟩ := a
    cases e <;> simp [constMono,num,eval_add,ih]

private def component (h : ℕ) : RatData :=
  ⟨mulPoly (betaData h).num (constMono (data limit h).terms),
    mulPoly (betaData h).den (data limit h).den⟩

private def addRat (p q : RatData) : RatData :=
  ⟨addPoly (mulPoly p.num q.den) (mulPoly q.num p.den), mulPoly p.den q.den⟩

private noncomputable def evalRat (p : RatData) : K := horner x p.num / horner x p.den

private lemma eval_addRat (p q : RatData) (hp : horner x p.den≠0) (hq : horner x q.den≠0) :
    evalRat (addRat p q)=evalRat p+evalRat q := by
  simp only [evalRat,addRat,eval_add,eval_mul]
  field_simp

private lemma component_ne (h : ℕ) : horner x (component h).den ≠ 0 := by
  rw [component,eval_mul]
  exact mul_ne_zero (horner_ne _ (beta_ne _)) (horner_ne _ (data_ne _ _))

private lemma eval_component (h : ℕ) : evalRat (component h)=bk h*pk limit h 1 0 := by
  simp only [evalRat,component,bk,pk,eval_mul,eval_constMono,mul_div_mul_comm]

private def initialRat : ℕ → RatData
  | 0 => ⟨[],[1]⟩
  | h+1 => addRat (initialRat h) (component h)

private lemma prefix_ne (h : ℕ) : horner x (initialRat h).den ≠ 0 := by
  induction h with
  | zero => simp [initialRat,horner]
  | succ h ih =>
    rw [initialRat,addRat,eval_mul]
    exact mul_ne_zero ih (component_ne _)

private lemma eval_prefix (h : ℕ) : evalRat (initialRat h)=∑ i ∈ Finset.range h, bk i*pk limit i 1 0 := by
  induction h with
  | zero => simp [evalRat,initialRat,horner]
  | succ h ih => rw [initialRat,eval_addRat _ _ (prefix_ne _) (component_ne _),ih,eval_component,Finset.sum_range_succ]

private def trim (p : List ℤ) : List ℤ :=
  match p with
  | [] => []
  | a::as =>
      let t := trim as
      if a = 0 ∧ t = [] then [] else a::t

private lemma eval_trim (p : List ℤ) : horner x (trim p)=horner x p := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    rw [trim]
    split
    · rename_i h
      rcases h with ⟨rfl,h⟩
      rw [h] at ih
      simp only [horner,Int.cast_zero,←ih,mul_zero,zero_add]
    · rw [horner,ih,horner]

set_option maxRecDepth 70000 in
set_option maxHeartbeats 4000000 in
private lemma numerical : trim (0 :: mulPoly (initialRat (limit+1)).num denominator) =
    trim (mulPoly numerator (initialRat (limit+1)).den) := by decide +kernel

private lemma gf_exact : series*horner X denominator=horner X numerator := by
  apply emb_inj
  simp only [series,F,map_mul,map_sum,map_horner,emb_beta,emb_P,
    Nat.cast_one,Nat.cast_zero,map_one,map_zero,pow_zero,pow_one,mul_one]
  rw [←eval_prefix]
  have eq := congrArg (horner x) numerical
  rw [eval_trim,eval_trim,eval_mul,horner,eval_mul,Int.cast_zero,zero_add] at eq
  rw [evalRat]
  field_simp [prefix_ne]
  simpa only [mul_assoc,mul_comm,mul_left_comm] using eq

private lemma convolution (n : ℕ) :
    ((List.range (n+1)).map fun k => denominator[k]?.getD 0 * a (n-k)).sum =
      numerator[n]?.getD 0 := by
  have e : horner X denominator*series=horner X numerator := by rw [mul_comm,gf_exact]
  have h := congrArg (PowerSeries.coeff n) e
  simp only [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,horner_coeff,seq_coeff] at h
  rw [←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  exact_mod_cast h

end OMA.IsoscentCounting

open OMA.IsoscentCounting in
theorem OMA.solution : type_of% @OMA.S_oeis_a243230.main := convolution
