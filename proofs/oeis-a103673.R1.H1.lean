import OMAReductions.R_oeis_a103673_R1
import Mathlib

/-!
# Proof of oeis-a103673.R1.H1

Verifies for all `65 < n ≤ 1000` that `Nat.digits 2 120` is an infix of `Nat.digits 2 n!`
by checking `((n! % M1600) >>> k) % 128 = 120` across 10 incremental 100-step chunks
(`decide +kernel`, zero `native_decide`) and dropping `k` binary digits (`digits_drop`).
-/

namespace OEIS_A103673_H1

open OMA.S_oeis_a103673

private theorem digits_drop (m k : ℕ) : (Nat.digits 2 m).drop k = Nat.digits 2 (m / 2 ^ k) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hm), List.drop_succ_cons, ih,
          Nat.pow_succ', Nat.div_div_eq_div_mul]

private theorem digits_120_prefix {q : ℕ} (hq : q % 128 = 120) :
    Nat.digits 2 120 <+: Nat.digits 2 q := by
  have hd120 : Nat.digits 2 120 = [0, 0, 0, 1, 1, 1, 1] := by decide
  rw [hd120]
  have h0 : 0 < q := by omega
  have h1 : 0 < q / 2 := by omega
  have h2 : 0 < q / 2 / 2 := by omega
  have h3 : 0 < q / 2 / 2 / 2 := by omega
  have h4 : 0 < q / 2 / 2 / 2 / 2 := by omega
  have h5 : 0 < q / 2 / 2 / 2 / 2 / 2 := by omega
  have h6 : 0 < q / 2 / 2 / 2 / 2 / 2 / 2 := by omega
  rw [Nat.digits_def' (by decide) h0, Nat.digits_def' (by decide) h1,
      Nat.digits_def' (by decide) h2, Nat.digits_def' (by decide) h3,
      Nat.digits_def' (by decide) h4, Nat.digits_def' (by decide) h5,
      Nat.digits_def' (by decide) h6]
  have r0 : q % 2 = 0 := by omega
  have r1 : (q / 2) % 2 = 0 := by omega
  have r2 : (q / 2 / 2) % 2 = 0 := by omega
  have r3 : (q / 2 / 2 / 2) % 2 = 1 := by omega
  have r4 : (q / 2 / 2 / 2 / 2) % 2 = 1 := by omega
  have r5 : (q / 2 / 2 / 2 / 2 / 2) % 2 = 1 := by omega
  have r6 : (q / 2 / 2 / 2 / 2 / 2 / 2) % 2 = 1 := by omega
  rw [r0, r1, r2, r3, r4, r5, r6]
  exact ⟨Nat.digits 2 (q / 2 / 2 / 2 / 2 / 2 / 2 / 2), rfl⟩

private def M1600 : ℕ := (2 ^ 200) ^ 8

private theorem M1600_eq : M1600 = 2 ^ 1600 := (Nat.pow_mul 2 200 8).symm

private theorem infix_of_shift {m k : ℕ} (hk : k ≤ 1593)
    (h : ((m % M1600) / 2 ^ k) % 128 = 120) :
    (Nat.digits 2 120).IsInfix (Nat.digits 2 m) := by
  rw [M1600_eq] at h
  have hpow : 2 ^ 1600 = 2 ^ k * (128 * 2 ^ (1593 - k)) := by
    rw [show 1600 = k + (7 + (1593 - k)) by omega, pow_add, pow_add, show (2 : ℕ) ^ 7 = 128 by decide]
  have hsplit : m = m % 2 ^ 1600 + 2 ^ k * (128 * (2 ^ (1593 - k) * (m / 2 ^ 1600))) := by
    calc m = m % 2 ^ 1600 + 2 ^ 1600 * (m / 2 ^ 1600) := (Nat.mod_add_div m (2 ^ 1600)).symm
      _ = m % 2 ^ 1600 + 2 ^ k * (128 * (2 ^ (1593 - k) * (m / 2 ^ 1600))) := by rw [hpow]; ring
  have hdiv : m / 2 ^ k = (m % 2 ^ 1600) / 2 ^ k + 128 * (2 ^ (1593 - k) * (m / 2 ^ 1600)) := by
    conv_lhs => rw [hsplit]
    exact Nat.add_mul_div_left _ _ (pow_pos (by decide) k)
  have hmod128 : (m / 2 ^ k) % 128 = 120 := by
    rw [hdiv, Nat.add_mul_mod_self_left]; exact h
  obtain ⟨rest, hrest⟩ := digits_120_prefix hmod128
  rw [← digits_drop m k] at hrest
  refine ⟨(Nat.digits 2 m).take k, rest, ?_⟩
  rw [List.append_assoc, hrest, List.take_append_drop]

private def checkFrom (n fm fmEnd : ℕ) : List ℕ → Bool
  | [] => decide (fm = fmEnd)
  | k :: rest =>
    let fm' := (n * fm) % M1600
    (if n < 66 then true else decide (k ≤ 1593) && decide ((fm' >>> k) % 128 = 120)) &&
      checkFrom (n + 1) fm' fmEnd rest

private theorem checkFrom_sound (n fm fmEnd : ℕ) (ks : List ℕ)
    (hfm : fm = (n - 1).factorial % M1600) (hn1 : 1 ≤ n)
    (h : checkFrom n fm fmEnd ks = true) :
    fmEnd = (n + ks.length - 1).factorial % M1600 ∧
      ∀ i (hi : i < ks.length), 66 ≤ n + i →
        ks[i] ≤ 1593 ∧ (((n + i).factorial % M1600) / 2 ^ ks[i]) % 128 = 120 := by
  induction ks generalizing n fm with
  | nil =>
    simp only [checkFrom, decide_eq_true_eq, List.length_nil, add_zero] at h ⊢
    exact ⟨h.symm.trans hfm, fun i hi => by simp at hi⟩
  | cons k rest ih =>
    simp only [checkFrom, Bool.and_eq_true] at h
    have hmul : (n * fm) % M1600 = n.factorial % M1600 := by
      rw [hfm, Nat.mul_mod_mod]
      congr 1
      obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      exact (Nat.factorial_succ p).symm
    have hrec := ih (n + 1) ((n * fm) % M1600)
      (hmul.trans (congrArg (fun (x : ℕ) => Nat.factorial x % M1600) (Nat.add_sub_cancel n 1).symm)) (by omega) h.2
    refine ⟨hrec.1.trans (congrArg (fun (x : ℕ) => Nat.factorial x % M1600) (by simp [List.length_cons]; try omega)), ?_⟩
    intro i hi h66
    cases i with
    | zero =>
      have hchk := h.1
      rw [if_neg (by omega), Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, Nat.shiftRight_eq_div_pow] at hchk
      rw [hmul] at hchk
      simpa using hchk
    | succ j =>
      have hj := hrec.2 j (by simp at hi; omega) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using hj

private def kC_0 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 130, 80, 86, 88, 64, 162, 128, 232, 85, 68, 90, 113, 71, 177, 189, 371, 322, 339, 107, 78, 131, 92, 198, 169, 177, 145, 238, 241, 210, 208, 133, 197, 101, 152, 277]
private def kC_1 : List ℕ := [120, 150, 124, 125, 236, 306, 99, 132, 310, 148, 152, 106, 106, 407, 113, 313, 364, 162, 135, 113, 134, 157, 249, 147, 173, 230, 381, 388, 132, 161, 301, 244, 251, 128, 196, 291, 139, 204, 265, 266, 392, 491, 274, 143, 337, 161, 439, 190, 305, 163, 379, 160, 607, 190, 307, 500, 473, 150, 365, 259, 435, 238, 156, 342, 419, 294, 159, 195, 346, 163, 221, 184, 182, 309, 216, 308, 195, 447, 423, 173, 289, 232, 174, 191, 213, 203, 178, 208, 189, 274, 215, 454, 349, 241, 372, 388, 441, 296, 662, 598]
private def kC_2 : List ℕ := [509, 492, 281, 228, 794, 343, 408, 214, 301, 225, 283, 279, 345, 210, 709, 259, 541, 476, 335, 476, 259, 221, 332, 218, 218, 219, 392, 463, 366, 239, 949, 459, 231, 309, 277, 320, 354, 229, 315, 233, 233, 370, 255, 324, 254, 300, 278, 240, 471, 487, 531, 362, 322, 546, 314, 322, 259, 268, 290, 468, 463, 256, 419, 398, 318, 316, 400, 289, 404, 302, 340, 386, 972, 382, 304, 270, 626, 300, 271, 350, 304, 572, 405, 288, 333, 312, 316, 380, 343, 290, 363, 316, 293, 402, 329, 290, 298, 299, 363, 328]
private def kC_3 : List ℕ := [293, 374, 465, 506, 312, 375, 309, 424, 341, 348, 434, 314, 342, 325, 478, 470, 330, 309, 501, 404, 499, 713, 316, 318, 415, 370, 551, 322, 513, 630, 554, 452, 464, 443, 326, 482, 357, 362, 442, 569, 623, 535, 366, 337, 362, 410, 426, 340, 443, 726, 380, 417, 735, 446, 358, 382, 573, 687, 356, 414, 353, 518, 393, 627, 534, 531, 357, 956, 402, 496, 372, 657, 558, 522, 396, 494, 372, 486, 369, 377, 380, 379, 507, 407, 411, 700, 641, 481, 444, 419, 429, 463, 519, 413, 433, 476, 521, 427, 413, 420]
private def kC_4 : List ℕ := [437, 760, 534, 456, 397, 632, 403, 528, 643, 473, 402, 613, 649, 418, 874, 524, 414, 459, 438, 663, 518, 612, 553, 417, 476, 423, 446, 512, 420, 443, 431, 730, 438, 542, 426, 653, 428, 531, 443, 684, 474, 848, 438, 1195, 542, 453, 492, 442, 442, 443, 632, 575, 514, 454, 553, 860, 456, 507, 747, 667, 491, 592, 811, 494, 786, 468, 663, 460, 604, 514, 461, 477, 472, 473, 800, 535, 490, 468, 472, 473, 473, 474, 676, 663, 529, 894, 577, 622, 497, 525, 617, 654, 516, 484, 920, 488, 488, 544, 675, 713]
private def kC_5 : List ℕ := [942, 637, 553, 495, 537, 558, 1288, 574, 850, 665, 537, 546, 519, 534, 542, 537, 947, 512, 643, 713, 529, 538, 752, 531, 522, 548, 640, 557, 644, 588, 566, 526, 716, 582, 527, 941, 613, 728, 564, 594, 675, 564, 558, 567, 577, 588, 803, 557, 542, 670, 696, 643, 546, 686, 984, 556, 683, 792, 550, 643, 629, 762, 555, 680, 557, 595, 665, 567, 594, 640, 1040, 689, 754, 620, 607, 593, 621, 659, 785, 587, 574, 665, 835, 715, 668, 729, 763, 644, 643, 611, 1057, 586, 586, 855, 606, 611, 646, 590, 640, 673]
private def kC_6 : List ℕ := [604, 594, 620, 648, 671, 687, 635, 649, 660, 648, 603, 739, 711, 728, 606, 782, 778, 756, 693, 612, 694, 667, 778, 896, 634, 848, 618, 754, 620, 874, 658, 655, 703, 835, 677, 725, 633, 628, 893, 737, 666, 839, 636, 638, 660, 647, 807, 822, 642, 911, 883, 786, 645, 669, 772, 650, 650, 835, 661, 680, 794, 654, 694, 706, 830, 684, 707, 670, 660, 805, 661, 791, 1037, 849, 736, 689, 1147, 762, 747, 968, 790, 779, 735, 707, 1119, 689, 797, 681, 681, 748, 749, 823, 815, 723, 1007, 719, 688, 960, 698, 691]
private def kC_7 : List ℕ := [713, 887, 706, 850, 733, 993, 704, 1218, 701, 880, 806, 1202, 747, 898, 737, 775, 754, 830, 806, 790, 935, 714, 744, 866, 775, 744, 784, 798, 975, 779, 751, 824, 723, 934, 724, 739, 739, 783, 747, 819, 732, 758, 887, 736, 806, 742, 906, 795, 739, 786, 785, 855, 882, 1034, 922, 779, 838, 865, 801, 926, 820, 852, 752, 842, 855, 814, 943, 938, 809, 893, 806, 886, 860, 797, 983, 1153, 781, 897, 898, 1103, 1196, 785, 802, 805, 961, 894, 779, 934, 814, 1197, 1206, 789, 931, 816, 858, 823, 1070, 828, 963, 824]
private def kC_8 : List ℕ := [840, 1067, 795, 1046, 846, 827, 798, 1076, 902, 802, 1200, 862, 811, 1223, 816, 927, 839, 822, 1005, 904, 828, 971, 834, 821, 852, 1148, 989, 1223, 947, 970, 1122, 996, 892, 933, 1045, 838, 829, 860, 1034, 1007, 842, 902, 1361, 957, 851, 1448, 995, 841, 841, 983, 914, 991, 1062, 845, 1287, 876, 944, 849, 915, 1578, 905, 1059, 907, 960, 985, 1054, 1189, 860, 953, 1269, 867, 923, 1124, 865, 871, 1095, 1056, 951, 896, 898, 915, 1056, 1023, 1172, 1007, 909, 888, 979, 1080, 924, 1032, 939, 933, 1196, 910, 890, 890, 891, 940, 1295]
private def kC_9 : List ℕ := [909, 1542, 941, 918, 924, 1260, 1039, 966, 991, 1012, 1219, 1048, 1071, 1001, 906, 1149, 991, 1059, 1011, 997, 1124, 933, 948, 1028, 978, 1095, 943, 993, 1090, 1162, 979, 1318, 924, 1044, 1172, 935, 928, 1007, 1078, 1069, 1321, 980, 932, 1374, 1170, 1023, 1039, 1053, 1112, 1015, 1089, 984, 992, 1324, 1049, 1086, 966, 947, 968, 953, 953, 954, 994, 1131, 1053, 979, 965, 1322, 1057, 1057, 1002, 1056, 1280, 1026, 1244, 1037, 1138, 1037, 1138, 971, 1081, 1061, 972, 981, 1083, 1034, 1085, 995, 982, 979, 1249, 984, 984, 985, 1055, 1001, 1119, 1430, 1003, 1058]

private def fmVals : List ℕ := [
  1,
  93326215443944152681699238856266700490715968264381621468592963895217599993229915608941463976156518286253697920827223758251185210916864000000000000000000000000,
  788657867364790503552363213932185062295135977687173263294742533244359449963403342920304284011984623904177212138919638830257642790242637105061926624952829931113462857270763317237396988943922445621451664240254033291864131227428294853277524242407573903240321257405579568660226031904170324062351700858796178922222789623703897374720000000000000000000000000000000000000000000000000,
  41008051531266898718724744665244679665151953898382423992302751697870954107408452174115115433882895732592125246540093051015887997852968436163415695027462959635056801062669065992781490057562109284696074416039026178735512247425432353518829184816693879224243271662107200743797618825062214069272961907160020148108284901271350277377469220364652502445377089955426584790880479220486065743289269183633248259208475150886072374838293491298075484183643924767809443587521041010278294224552067072,
  39812130088331558821742217470358859809734748876205817120484931875787665062990564167873470460406447154686056957470054135063883684640824400950025461553295706671804403971011631206405314240025087735248277041240783791824823056258121167705292851222639543230197013476222028434394257539421371198846627954742316672444992776543818416438433211364607116781688183366047225931382649254890528692332827555745481586628462730474608804648334383192281831424432695026112369320565050118674910812055797760,
  39945142580278426043564266993627159287550457353875450853684794996950709530870983799776839031931760461684173631774823316990672014186939967650141286240811151893748634870082888170939283403920571599175710491438346834104737653949506868312578113282824301316746475105709167373342681381240693578897026994584551842225125537603056038394325271147989549031409838219528944243531322799753301430772030341673395762089554219198231976085494943881259782037329099930801443682045625331321971449983401984,
  29832083585495574640118712822088655401091879228676438116515765006167397643466974479668876890124611189824214816818716445137014657433368947086191185966156249083917536728607309876012559100442899048420828513460569610968850199483399818175334258704827176639811173755041117613521364004637244535188106659479663954772817306726330596743299151727051039765427728931847076322492082935697385664920060029517081387005774913769445943384991945041434686691556603720245448784685043441910952976894132224,
  37622835760117701861511808981477068393876696124518361697185767184195080801572297481252480820095826295212762128252685073864410701937578671534871722005114496050751935726774125633781451187525974725352593120029098012540140852165930187482378903549918828028213267835798438649542452679723589834307245208161017105786170183272872777155794249791478797737014409721783460010835721163657530252833071816342870807001590026401253153049399014776879623335898756458420971440791154113680965171666747392,
  34735840963172679116860935894197085804208746893274511985428881911901455953902104388889281744655389558018805477052883569397892315237972852336352797107238660914148252677159278310696450642118777155828059769493683061667552471187850616603772996990551276701180525875458457829374723421702822155311472229577079806344323816835916286536587056297168313569098153429308875984897058117079621242179216388084766553333772195302417552069674489584868274717640865953975910410924793899497673160908603392,
  22472675693041437057390222111590340723227098696810413755247274241443330232359240742162813451441168567254234919421640173759462172251333800372460763149806404398543077152552858351837339717891293195089709455689879080281548543899883828844157038399513308077495490094577599811469114697118768701641600539023607364796146221786452315619810666818612911364549997350952114483754295422019489892342978846676054555402249811802285929153140962783208728138620142005034005479802978661951155161937215488,
  14227490741158283377711213579891931480021013686946135609326362227922784085992469589148887122156063760328492510487772352289783584316201057310873819245559908181849491288190193776589482725896830396858600179491418357044529410446491724139634789119277858531499700446535502472328658526073138232960756663387512818952804027687698020188655456313876020210050739070921707709278964827298959015777699146766268395797910052933242202422792030558251855628914919479684486861699821387055753256515928064
]

private theorem chk_0 : checkFrom 1 (fmVals.getD 0 0) (fmVals.getD 1 0) kC_0 = true := by decide +kernel
private theorem chk_1 : checkFrom 101 (fmVals.getD 1 0) (fmVals.getD 2 0) kC_1 = true := by decide +kernel
private theorem chk_2 : checkFrom 201 (fmVals.getD 2 0) (fmVals.getD 3 0) kC_2 = true := by decide +kernel
private theorem chk_3 : checkFrom 301 (fmVals.getD 3 0) (fmVals.getD 4 0) kC_3 = true := by decide +kernel
private theorem chk_4 : checkFrom 401 (fmVals.getD 4 0) (fmVals.getD 5 0) kC_4 = true := by decide +kernel
private theorem chk_5 : checkFrom 501 (fmVals.getD 5 0) (fmVals.getD 6 0) kC_5 = true := by decide +kernel
private theorem chk_6 : checkFrom 601 (fmVals.getD 6 0) (fmVals.getD 7 0) kC_6 = true := by decide +kernel
private theorem chk_7 : checkFrom 701 (fmVals.getD 7 0) (fmVals.getD 8 0) kC_7 = true := by decide +kernel
private theorem chk_8 : checkFrom 801 (fmVals.getD 8 0) (fmVals.getD 9 0) kC_8 = true := by decide +kernel
private theorem chk_9 : checkFrom 901 (fmVals.getD 9 0) (fmVals.getD 10 0) kC_9 = true := by decide +kernel

private theorem fm_spec : ∀ i ≤ 10, fmVals.getD i 0 = (100 * i).factorial % M1600 := by
  intro i hi
  induction i with
  | zero =>
    have h1 : 1 < M1600 := by
      rw [M1600]; exact one_lt_pow₀ (one_lt_pow₀ (by decide) (by decide)) (by decide)
    rw [show fmVals.getD 0 0 = 1 by rfl, Nat.mul_zero, Nat.factorial_zero, Nat.mod_eq_of_lt h1]
  | succ i ih =>
    have ih' := ih (by omega)
    have hi10 : i < 10 := by omega
    interval_cases i
    · have hfm := ih'.trans (congrArg (fun (x : ℕ) => Nat.factorial x % M1600) (by decide : 100 * 0 = 1 - 1))
      have hs := (checkFrom_sound 1 (fmVals.getD 0 0) (fmVals.getD 1 0) kC_0 hfm (by omega) chk_0).1
      exact hs.trans (congrArg (fun (x : ℕ) => Nat.factorial x % M1600) (by decide : 1 + kC_0.length - 1 = 100 * (0 + 1)))
    · have hfm := ih'.trans (congrArg (fun (x : ℕ) => Nat.factorial x % M1600) (by decide : 100 * 1 = 101 - 1))
      have hs := (checkFrom_sound 101 (fmVals.getD 1 0) (fmVals.getD 2 0) kC_1 hfm (by omega) chk_1).1
      exact hs.trans (congrArg (fun (x : ℕ) => Nat.factorial x % M1600) (by decide : 101 + kC_1.length - 1 = 100 * (1 + 1)))
    · have hfm := ih'.trans (congrArg (fun (x : ℕ) => Nat.factorial x % M1600) (by decide : 100 * 2 = 201 - 1))
      have hs := (checkFrom_sound 201 (fmVals.getD 2 0) (fmVals.getD 3 0) kC_2 hfm (by omega) chk_2).1
      exact hs.trans (congrArg (fun (x : ℕ) => Nat.factorial x % M1600) (by decide : 201 + kC_2.length - 1 = 100 * (2 + 1)))
    · have hfm := ih'.trans (congrArg (fun (x : ℕ) => Nat.factorial x % M1600) (by decide : 100 * 3 = 301 - 1))
      have hs := (checkFrom_sound 301 (fmVals.getD 3 0) (fmVals.getD 4 0) kC_3 hfm (by omega) chk_3).1
      exact hs.trans (congrArg (fun (x : ℕ) => Nat.factorial x % M1600) (by decide : 301 + kC_3.length - 1 = 100 * (3 + 1)))
    · have hfm := ih'.trans (congrArg (fun (x : ℕ) => Nat.factorial x % M1600) (by decide : 100 * 4 = 401 - 1))
      have hs := (checkFrom_sound 401 (fmVals.getD 4 0) (fmVals.getD 5 0) kC_4 hfm (by omega) chk_4).1
      exact hs.trans (congrArg (fun (x : ℕ) => Nat.factorial x % M1600) (by decide : 401 + kC_4.length - 1 = 100 * (4 + 1)))
    · have hfm := ih'.trans (congrArg (fun (x : ℕ) => Nat.factorial x % M1600) (by decide : 100 * 5 = 501 - 1))
      have hs := (checkFrom_sound 501 (fmVals.getD 5 0) (fmVals.getD 6 0) kC_5 hfm (by omega) chk_5).1
      exact hs.trans (congrArg (fun (x : ℕ) => Nat.factorial x % M1600) (by decide : 501 + kC_5.length - 1 = 100 * (5 + 1)))
    · have hfm := ih'.trans (congrArg (fun (x : ℕ) => Nat.factorial x % M1600) (by decide : 100 * 6 = 601 - 1))
      have hs := (checkFrom_sound 601 (fmVals.getD 6 0) (fmVals.getD 7 0) kC_6 hfm (by omega) chk_6).1
      exact hs.trans (congrArg (fun (x : ℕ) => Nat.factorial x % M1600) (by decide : 601 + kC_6.length - 1 = 100 * (6 + 1)))
    · have hfm := ih'.trans (congrArg (fun (x : ℕ) => Nat.factorial x % M1600) (by decide : 100 * 7 = 701 - 1))
      have hs := (checkFrom_sound 701 (fmVals.getD 7 0) (fmVals.getD 8 0) kC_7 hfm (by omega) chk_7).1
      exact hs.trans (congrArg (fun (x : ℕ) => Nat.factorial x % M1600) (by decide : 701 + kC_7.length - 1 = 100 * (7 + 1)))
    · have hfm := ih'.trans (congrArg (fun (x : ℕ) => Nat.factorial x % M1600) (by decide : 100 * 8 = 801 - 1))
      have hs := (checkFrom_sound 801 (fmVals.getD 8 0) (fmVals.getD 9 0) kC_8 hfm (by omega) chk_8).1
      exact hs.trans (congrArg (fun (x : ℕ) => Nat.factorial x % M1600) (by decide : 801 + kC_8.length - 1 = 100 * (8 + 1)))
    · have hfm := ih'.trans (congrArg (fun (x : ℕ) => Nat.factorial x % M1600) (by decide : 100 * 9 = 901 - 1))
      have hs := (checkFrom_sound 901 (fmVals.getD 9 0) (fmVals.getD 10 0) kC_9 hfm (by omega) chk_9).1
      exact hs.trans (congrArg (fun (x : ℕ) => Nat.factorial x % M1600) (by decide : 901 + kC_9.length - 1 = 100 * (9 + 1)))

end OEIS_A103673_H1

theorem OMA.solution : OMA.R_oeis_a103673_R1.H1 := by
  intro n hn1 hn2
  have hdiv : (n - 1) / 100 < 10 := by omega
  interval_cases hci : (n - 1) / 100
  · have hlen : (n - 1) % 100 < OEIS_A103673_H1.kC_0.length := by
      change (n - 1) % 100 < 100; omega
    have hfm := (OEIS_A103673_H1.fm_spec 0 (by omega)).trans (congrArg (fun (x : ℕ) => Nat.factorial x % OEIS_A103673_H1.M1600) (by decide : 100 * 0 = 1 - 1))
    have hchk := (OEIS_A103673_H1.checkFrom_sound 1 _ _ _ hfm (by omega) OEIS_A103673_H1.chk_0).2 ((n - 1) % 100) hlen (by omega)
    rw [show 1 + (n - 1) % 100 = n by omega] at hchk
    unfold OMA.S_oeis_a103673.a
    rw [if_pos (OEIS_A103673_H1.infix_of_shift hchk.1 hchk.2)]
  · have hlen : (n - 1) % 100 < OEIS_A103673_H1.kC_1.length := by
      change (n - 1) % 100 < 100; omega
    have hfm := (OEIS_A103673_H1.fm_spec 1 (by omega)).trans (congrArg (fun (x : ℕ) => Nat.factorial x % OEIS_A103673_H1.M1600) (by decide : 100 * 1 = 101 - 1))
    have hchk := (OEIS_A103673_H1.checkFrom_sound 101 _ _ _ hfm (by omega) OEIS_A103673_H1.chk_1).2 ((n - 1) % 100) hlen (by omega)
    rw [show 101 + (n - 1) % 100 = n by omega] at hchk
    unfold OMA.S_oeis_a103673.a
    rw [if_pos (OEIS_A103673_H1.infix_of_shift hchk.1 hchk.2)]
  · have hlen : (n - 1) % 100 < OEIS_A103673_H1.kC_2.length := by
      change (n - 1) % 100 < 100; omega
    have hfm := (OEIS_A103673_H1.fm_spec 2 (by omega)).trans (congrArg (fun (x : ℕ) => Nat.factorial x % OEIS_A103673_H1.M1600) (by decide : 100 * 2 = 201 - 1))
    have hchk := (OEIS_A103673_H1.checkFrom_sound 201 _ _ _ hfm (by omega) OEIS_A103673_H1.chk_2).2 ((n - 1) % 100) hlen (by omega)
    rw [show 201 + (n - 1) % 100 = n by omega] at hchk
    unfold OMA.S_oeis_a103673.a
    rw [if_pos (OEIS_A103673_H1.infix_of_shift hchk.1 hchk.2)]
  · have hlen : (n - 1) % 100 < OEIS_A103673_H1.kC_3.length := by
      change (n - 1) % 100 < 100; omega
    have hfm := (OEIS_A103673_H1.fm_spec 3 (by omega)).trans (congrArg (fun (x : ℕ) => Nat.factorial x % OEIS_A103673_H1.M1600) (by decide : 100 * 3 = 301 - 1))
    have hchk := (OEIS_A103673_H1.checkFrom_sound 301 _ _ _ hfm (by omega) OEIS_A103673_H1.chk_3).2 ((n - 1) % 100) hlen (by omega)
    rw [show 301 + (n - 1) % 100 = n by omega] at hchk
    unfold OMA.S_oeis_a103673.a
    rw [if_pos (OEIS_A103673_H1.infix_of_shift hchk.1 hchk.2)]
  · have hlen : (n - 1) % 100 < OEIS_A103673_H1.kC_4.length := by
      change (n - 1) % 100 < 100; omega
    have hfm := (OEIS_A103673_H1.fm_spec 4 (by omega)).trans (congrArg (fun (x : ℕ) => Nat.factorial x % OEIS_A103673_H1.M1600) (by decide : 100 * 4 = 401 - 1))
    have hchk := (OEIS_A103673_H1.checkFrom_sound 401 _ _ _ hfm (by omega) OEIS_A103673_H1.chk_4).2 ((n - 1) % 100) hlen (by omega)
    rw [show 401 + (n - 1) % 100 = n by omega] at hchk
    unfold OMA.S_oeis_a103673.a
    rw [if_pos (OEIS_A103673_H1.infix_of_shift hchk.1 hchk.2)]
  · have hlen : (n - 1) % 100 < OEIS_A103673_H1.kC_5.length := by
      change (n - 1) % 100 < 100; omega
    have hfm := (OEIS_A103673_H1.fm_spec 5 (by omega)).trans (congrArg (fun (x : ℕ) => Nat.factorial x % OEIS_A103673_H1.M1600) (by decide : 100 * 5 = 501 - 1))
    have hchk := (OEIS_A103673_H1.checkFrom_sound 501 _ _ _ hfm (by omega) OEIS_A103673_H1.chk_5).2 ((n - 1) % 100) hlen (by omega)
    rw [show 501 + (n - 1) % 100 = n by omega] at hchk
    unfold OMA.S_oeis_a103673.a
    rw [if_pos (OEIS_A103673_H1.infix_of_shift hchk.1 hchk.2)]
  · have hlen : (n - 1) % 100 < OEIS_A103673_H1.kC_6.length := by
      change (n - 1) % 100 < 100; omega
    have hfm := (OEIS_A103673_H1.fm_spec 6 (by omega)).trans (congrArg (fun (x : ℕ) => Nat.factorial x % OEIS_A103673_H1.M1600) (by decide : 100 * 6 = 601 - 1))
    have hchk := (OEIS_A103673_H1.checkFrom_sound 601 _ _ _ hfm (by omega) OEIS_A103673_H1.chk_6).2 ((n - 1) % 100) hlen (by omega)
    rw [show 601 + (n - 1) % 100 = n by omega] at hchk
    unfold OMA.S_oeis_a103673.a
    rw [if_pos (OEIS_A103673_H1.infix_of_shift hchk.1 hchk.2)]
  · have hlen : (n - 1) % 100 < OEIS_A103673_H1.kC_7.length := by
      change (n - 1) % 100 < 100; omega
    have hfm := (OEIS_A103673_H1.fm_spec 7 (by omega)).trans (congrArg (fun (x : ℕ) => Nat.factorial x % OEIS_A103673_H1.M1600) (by decide : 100 * 7 = 701 - 1))
    have hchk := (OEIS_A103673_H1.checkFrom_sound 701 _ _ _ hfm (by omega) OEIS_A103673_H1.chk_7).2 ((n - 1) % 100) hlen (by omega)
    rw [show 701 + (n - 1) % 100 = n by omega] at hchk
    unfold OMA.S_oeis_a103673.a
    rw [if_pos (OEIS_A103673_H1.infix_of_shift hchk.1 hchk.2)]
  · have hlen : (n - 1) % 100 < OEIS_A103673_H1.kC_8.length := by
      change (n - 1) % 100 < 100; omega
    have hfm := (OEIS_A103673_H1.fm_spec 8 (by omega)).trans (congrArg (fun (x : ℕ) => Nat.factorial x % OEIS_A103673_H1.M1600) (by decide : 100 * 8 = 801 - 1))
    have hchk := (OEIS_A103673_H1.checkFrom_sound 801 _ _ _ hfm (by omega) OEIS_A103673_H1.chk_8).2 ((n - 1) % 100) hlen (by omega)
    rw [show 801 + (n - 1) % 100 = n by omega] at hchk
    unfold OMA.S_oeis_a103673.a
    rw [if_pos (OEIS_A103673_H1.infix_of_shift hchk.1 hchk.2)]
  · have hlen : (n - 1) % 100 < OEIS_A103673_H1.kC_9.length := by
      change (n - 1) % 100 < 100; omega
    have hfm := (OEIS_A103673_H1.fm_spec 9 (by omega)).trans (congrArg (fun (x : ℕ) => Nat.factorial x % OEIS_A103673_H1.M1600) (by decide : 100 * 9 = 901 - 1))
    have hchk := (OEIS_A103673_H1.checkFrom_sound 901 _ _ _ hfm (by omega) OEIS_A103673_H1.chk_9).2 ((n - 1) % 100) hlen (by omega)
    rw [show 901 + (n - 1) % 100 = n by omega] at hchk
    unfold OMA.S_oeis_a103673.a
    rw [if_pos (OEIS_A103673_H1.infix_of_shift hchk.1 hchk.2)]
