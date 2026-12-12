import OMAReductions.R_oeis_a362527_R2

-- Credit: @romius
private def noSmallDivisor (n : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => decide (n % (j+2) ≠ 0) && noSmallDivisor n j

private theorem divisor_test {n j : ℕ} (ok : noSmallDivisor n j = true)
    {d : ℕ} (hd : 2 ≤ d) (hi : d ≤ j+1) : ¬ d ∣ n := by
  induction j with
  | zero => omega
  | succ j ih =>
    obtain ⟨fresh, prev⟩ := Bool.and_eq_true_iff.mp ok
    by_cases h : d = j+2
    · subst d
      exact fun hdiv => (of_decide_eq_true fresh) (Nat.mod_eq_zero_of_dvd hdiv)
    · exact ih prev (by omega)

private def primeCheck (n : ℕ) : Bool :=
  decide (2 ≤ n) && noSmallDivisor n (n.sqrt-1)

private theorem prime_of_check {n : ℕ} (ok : primeCheck n = true) : n.Prime := by
  obtain ⟨two, trial⟩ := Bool.and_eq_true_iff.mp ok
  exact Nat.prime_def_le_sqrt.mpr ⟨of_decide_eq_true two, fun d hd hi =>
    divisor_test trial hd (by omega)⟩

private def checkpointOK (limit : ℕ) : ℕ → List ℕ → Bool
  | lo, [] => decide (limit ≤ lo)
  | lo, hi :: rest =>
    (decide (lo < hi ∧ (hi-lo-1)^2+4 < 2*lo) && primeCheck hi) && checkpointOK limit hi rest

private theorem covered {limit lo : ℕ} {xs : List ℕ} (ok : checkpointOK limit lo xs = true)
    {p : ℕ} (hl : lo ≤ p) (hr : p < limit) :
    ∃ r : ℕ, r.Prime ∧ p < r ∧ (r-p-1)^2+4 < 2*p := by
  induction xs generalizing lo with
  | nil =>
    have last : limit ≤ lo := of_decide_eq_true ok
    omega
  | cons hi rest ih =>
    obtain ⟨edge, later⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨arith, isPrime⟩ := Bool.and_eq_true_iff.mp edge
    obtain ⟨_, short⟩ := of_decide_eq_true arith
    have prime := prime_of_check isPrime
    by_cases h : p < hi
    · refine ⟨hi, prime, h, ?_⟩
      have hsq := Nat.pow_le_pow_left (by omega : hi-p-1 ≤ hi-lo-1) 2
      omega
    · exact ih later (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_0 : checkpointOK 409 3 [5, 7, 11, 13, 17, 23, 29, 37, 43, 53, 61, 71, 83, 89, 103, 113, 127, 139, 151, 167, 181, 199, 211, 229, 251, 271, 293, 317, 337, 359, 383, 409] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_1 : checkpointOK 1627 409 [433, 463, 491, 523, 547, 577, 607, 641, 677, 709, 743, 773, 811, 839, 877, 919, 953, 997, 1039, 1069, 1109, 1153, 1201, 1249, 1297, 1327, 1373, 1423, 1471, 1523, 1579, 1627] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_2 : checkpointOK 3727 1627 [1669, 1723, 1777, 1831, 1889, 1951, 2011, 2069, 2131, 2179, 2243, 2309, 2377, 2441, 2503, 2557, 2621, 2693, 2767, 2837, 2909, 2971, 3049, 3121, 3191, 3271, 3347, 3413, 3491, 3571, 3643, 3727] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_3 : checkpointOK 6737 3727 [3803, 3889, 3967, 4057, 4139, 4229, 4297, 4373, 4463, 4549, 4643, 4733, 4831, 4919, 5011, 5107, 5209, 5309, 5413, 5507, 5591, 5693, 5791, 5897, 5987, 6091, 6199, 6311, 6421, 6529, 6637, 6737] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_4 : checkpointOK 10711 6737 [6841, 6949, 7057, 7159, 7253, 7369, 7489, 7607, 7727, 7841, 7963, 8089, 8209, 8329, 8447, 8573, 8699, 8831, 8963, 9091, 9221, 9349, 9479, 9613, 9749, 9887, 10009, 10151, 10289, 10433, 10567, 10711] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_5 : checkpointOK 15569 10711 [10853, 10993, 11131, 11279, 11423, 11551, 11701, 11839, 11987, 12119, 12269, 12421, 12577, 12721, 12853, 13009, 13171, 13331, 13487, 13649, 13807, 13967, 14107, 14251, 14419, 14563, 14731, 14897, 15061, 15233, 15401, 15569] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_6 : checkpointOK 21467 15569 [15739, 15913, 16091, 16267, 16447, 16619, 16787, 16963, 17137, 17321, 17497, 17683, 17863, 18049, 18233, 18413, 18593, 18773, 18959, 19141, 19333, 19507, 19699, 19891, 20089, 20287, 20483, 20681, 20879, 21067, 21269, 21467] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_7 : checkpointOK 28387 21467 [21673, 21881, 22091, 22291, 22501, 22709, 22921, 23131, 23339, 23549, 23767, 23981, 24197, 24413, 24631, 24851, 25073, 25261, 25471, 25693, 25919, 26141, 26357, 26573, 26801, 27031, 27259, 27487, 27701, 27919, 28151, 28387] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_8 : checkpointOK 36191 28387 [28621, 28859, 29077, 29311, 29537, 29761, 29989, 30223, 30469, 30713, 30949, 31193, 31397, 31643, 31891, 32143, 32381, 32633, 32887, 33119, 33377, 33629, 33889, 34147, 34403, 34651, 34913, 35171, 35437, 35677, 35933, 36191] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_9 : checkpointOK 45013 36191 [36457, 36721, 36979, 37243, 37511, 37783, 38053, 38329, 38603, 38873, 39139, 39419, 39679, 39953, 40231, 40507, 40787, 41057, 41341, 41627, 41911, 42197, 42487, 42773, 43063, 43331, 43613, 43891, 44179, 44453, 44741, 45013] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_10 : checkpointOK 54877 45013 [45307, 45599, 45893, 46187, 46489, 46771, 47059, 47363, 47659, 47963, 48271, 48571, 48883, 49193, 49499, 49811, 50123, 50423, 50741, 51059, 51361, 51679, 51991, 52313, 52631, 52951, 53269, 53593, 53917, 54217, 54547, 54877] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_11 : checkpointOK 65731 54877 [55207, 55529, 55849, 56179, 56509, 56843, 57179, 57503, 57839, 58171, 58511, 58831, 59167, 59509, 59833, 60169, 60509, 60821, 61169, 61519, 61861, 62213, 62563, 62903, 63247, 63601, 63949, 64303, 64661, 65011, 65371, 65731] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_12 : checkpointOK 77621 65731 [66089, 66449, 66809, 67169, 67531, 67891, 68239, 68597, 68963, 69317, 69677, 70051, 70423, 70793, 71167, 71537, 71909, 72287, 72661, 73043, 73421, 73783, 74167, 74551, 74933, 75307, 75689, 76079, 76463, 76847, 77239, 77621] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_13 : checkpointOK 90481 77621 [78007, 78401, 78797, 79193, 79589, 79987, 80387, 80783, 81181, 81569, 81973, 82373, 82763, 83137, 83537, 83939, 84349, 84751, 85159, 85571, 85933, 86341, 86753, 87151, 87559, 87977, 88397, 88817, 89237, 89659, 90073, 90481] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_14 : checkpointOK 104323 90481 [90907, 91331, 91757, 92179, 92593, 93001, 93427, 93851, 94273, 94693, 95111, 95539, 95971, 96401, 96827, 97259, 97687, 98129, 98573, 99017, 99439, 99881, 100313, 100747, 101183, 101627, 102077, 102523, 102967, 103421, 103867, 104323] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_15 : checkpointOK 119159 104323 [104779, 105229, 105683, 106129, 106543, 106993, 107453, 107903, 108359, 108821, 109279, 109741, 110183, 110651, 111121, 111593, 112061, 112507, 112979, 113453, 113921, 114377, 114847, 115327, 115807, 116279, 116747, 117223, 117703, 118189, 118673, 119159] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_16 : checkpointOK 135019 119159 [119633, 120121, 120607, 121081, 121571, 122053, 122533, 123017, 123503, 123997, 124493, 124991, 125471, 125963, 126461, 126961, 127453, 127951, 128449, 128951, 129457, 129959, 130469, 130973, 131479, 131969, 132469, 132971, 133481, 133993, 134507, 135019] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_17 : checkpointOK 151883 135019 [135533, 136043, 136559, 137077, 137597, 138113, 138637, 139133, 139661, 140177, 140689, 141209, 141731, 142237, 142771, 143291, 143827, 144349, 144887, 145423, 145963, 146477, 147011, 147551, 148091, 148633, 149173, 149717, 150247, 150791, 151339, 151883] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_18 : checkpointOK 169753 151883 [152429, 152981, 153533, 154087, 154643, 155191, 155747, 156269, 156823, 157363, 157907, 158449, 158993, 159553, 160117, 160681, 161237, 161783, 162343, 162907, 163477, 164039, 164599, 165173, 165721, 166297, 166871, 167449, 168023, 168601, 169181, 169753] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_19 : checkpointOK 188633 169753 [170327, 170899, 171481, 172049, 172633, 173219, 173807, 174389, 174959, 175543, 176129, 176713, 177301, 177893, 178489, 179083, 179671, 180263, 180847, 181439, 182041, 182641, 183203, 183809, 184409, 184999, 185599, 186191, 186799, 187409, 188021, 188633] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_20 : checkpointOK 208409 188633 [189239, 189853, 190409, 191027, 191627, 192239, 192859, 193469, 194087, 194707, 195329, 195931, 196549, 197161, 197779, 198397, 199021, 199637, 200257, 200881, 201511, 202129, 202757, 203393, 204023, 204641, 205267, 205883, 206519, 207139, 207769, 208409] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_21 : checkpointOK 229321 208409 [209039, 209669, 210317, 210961, 211597, 212243, 212881, 213533, 214177, 214831, 215483, 216133, 216791, 217439, 218087, 218737, 219389, 220021, 220681, 221327, 221989, 222647, 223313, 223969, 224633, 225299, 225961, 226631, 227303, 227977, 228647, 229321] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_22 : checkpointOK 251203 229321 [229981, 230653, 231331, 232007, 232681, 233357, 234029, 234713, 235397, 236077, 236749, 237409, 238099, 238789, 239461, 240151, 240841, 241517, 242201, 242887, 243583, 244261, 244957, 245653, 246349, 247031, 247729, 248431, 249133, 249833, 250501, 251203] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_23 : checkpointOK 274103 251203 [251903, 252611, 253321, 254027, 254731, 255443, 256147, 256831, 257539, 258253, 258971, 259691, 260411, 261127, 261847, 262567, 263287, 264013, 264739, 265459, 266183, 266909, 267637, 268343, 269069, 269791, 270509, 271241, 271969, 272693, 273367, 274103] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_24 : checkpointOK 297893 274103 [274843, 275581, 276323, 277063, 277793, 278503, 279221, 279967, 280711, 281431, 282167, 282917, 283669, 284423, 285161, 285871, 286619, 287347, 288089, 288839, 289589, 290351, 291113, 291877, 292631, 293357, 294103, 294869, 295601, 296369, 297133, 297893] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_25 : checkpointOK 322807 297893 [298651, 299419, 300193, 300967, 301711, 302483, 303257, 304033, 304813, 305593, 306367, 307147, 307919, 308701, 309481, 310243, 311027, 311807, 312589, 313373, 314161, 314953, 315743, 316531, 317327, 318107, 318889, 319687, 320483, 321247, 322039, 322807] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_26 : checkpointOK 348587 322807 [323599, 324403, 325201, 325999, 326779, 327583, 328381, 329191, 329999, 330793, 331603, 332417, 333233, 334049, 334861, 335669, 336463, 337283, 338033, 338851, 339673, 340481, 341303, 342107, 342929, 343727, 344543, 345329, 346147, 346963, 347779, 348587] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_27 : checkpointOK 375481 348587 [349411, 350237, 351061, 351887, 352711, 353531, 354371, 355211, 356039, 356869, 357703, 358541, 359377, 360223, 361069, 361919, 362759, 363611, 364459, 365303, 366139, 366983, 367831, 368689, 369539, 370399, 371257, 372107, 372943, 373783, 374641, 375481] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_28 : checkpointOK 403339 375481 [376307, 377173, 378041, 378901, 379751, 380623, 381487, 382357, 383221, 384089, 384961, 385837, 386713, 387587, 388459, 389303, 390161, 391031, 391907, 392767, 393649, 394529, 395407, 396293, 397183, 398063, 398941, 399793, 400681, 401567, 402443, 403339] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_29 : checkpointOK 432251 403339 [404221, 405091, 405991, 406883, 407783, 408677, 409579, 410477, 411379, 412277, 413183, 414083, 414991, 415901, 416797, 417691, 418603, 419513, 420421, 421331, 422249, 423133, 424037, 424939, 425861, 426779, 427681, 428579, 429503, 430427, 431339, 432251] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_30 : checkpointOK 462149 432251 [433151, 434081, 434989, 435913, 436841, 437771, 438707, 439639, 440569, 441499, 442439, 443369, 444307, 445229, 446141, 447079, 448013, 448939, 449879, 450817, 451753, 452701, 453643, 454579, 455531, 456461, 457411, 458363, 459317, 460267, 461207, 462149] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_31 : checkpointOK 493049 462149 [463103, 464047, 465011, 465947, 466913, 467879, 468841, 469801, 470749, 471719, 472691, 473659, 474629, 475597, 476519, 477469, 478441, 479419, 480391, 481363, 482323, 483289, 484259, 485209, 486193, 487177, 488161, 489133, 490121, 491083, 492067, 493049] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_32 : checkpointOK 525043 493049 [494041, 495017, 496007, 496999, 497993, 498989, 499979, 500977, 501971, 502973, 503969, 504967, 505969, 506963, 507961, 508969, 509963, 510943, 511939, 512929, 513937, 514949, 515951, 516959, 517967, 518983, 519997, 521009, 522017, 523031, 524053, 525043] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_33 : checkpointOK 558067 525043 [526067, 527081, 528107, 529129, 530143, 531173, 532199, 533227, 534253, 535273, 536293, 537307, 538333, 539351, 540389, 541417, 542447, 543463, 544501, 545543, 546587, 547627, 548671, 549719, 550763, 551813, 552859, 553901, 554951, 555967, 557021, 558067] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_34 : checkpointOK 592073 558067 [559123, 560179, 561229, 562283, 563327, 564373, 565429, 566453, 567499, 568549, 569609, 570677, 571741, 572807, 573871, 574939, 576001, 577069, 578131, 579199, 580259, 581333, 582409, 583481, 584561, 585643, 586723, 587789, 588871, 589933, 590987, 592073] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_35 : checkpointOK 627017 592073 [593149, 594227, 595313, 596399, 597473, 598541, 599629, 600703, 601771, 602867, 603949, 605039, 606131, 607219, 608303, 609403, 610501, 611603, 612679, 613763, 614863, 615971, 617077, 618173, 619279, 620383, 621473, 622577, 623683, 624797, 625913, 627017] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_36 : checkpointOK 663097 627017 [628127, 629243, 630353, 631471, 632591, 633667, 634793, 635917, 637003, 638123, 639253, 640369, 641491, 642623, 643751, 644881, 646013, 647147, 648283, 649421, 650549, 651689, 652831, 653969, 655111, 656237, 657383, 658507, 659653, 660799, 661949, 663097] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_37 : checkpointOK 700109 663097 [664243, 665387, 666541, 667691, 668821, 669971, 671123, 672271, 673429, 674563, 675713, 676861, 678023, 679183, 680347, 681497, 682657, 683821, 684989, 686149, 687317, 688477, 689641, 690793, 691949, 693103, 694277, 695447, 696623, 697787, 698939, 700109] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_38 : checkpointOK 738173 700109 [701291, 702469, 703643, 704819, 706003, 707191, 708371, 709561, 710713, 711899, 713077, 714257, 715453, 716633, 717817, 719011, 720211, 721397, 722599, 723799, 724993, 726191, 727369, 728573, 729779, 730973, 732181, 733391, 734567, 735751, 736961, 738173] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_39 : checkpointOK 777181 738173 [739379, 740591, 741809, 743027, 744239, 745397, 746597, 747811, 749027, 750229, 751453, 752651, 753859, 755087, 756293, 757517, 758743, 759973, 761203, 762409, 763627, 764857, 766091, 767323, 768541, 769781, 771019, 772231, 773473, 774703, 775939, 777181] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_40 : checkpointOK 817169 777181 [778417, 779663, 780889, 782137, 783379, 784627, 785879, 787123, 788377, 789631, 790883, 792131, 793379, 794593, 795829, 797077, 798331, 799573, 800801, 802037, 803287, 804553, 805811, 807077, 808343, 809603, 810871, 812137, 813401, 814643, 815897, 817169] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_41 : checkpointOK 858269 817169 [818429, 819701, 820969, 822233, 823499, 824779, 826061, 827347, 828601, 829883, 831167, 832457, 833747, 835039, 836327, 837619, 838913, 840197, 841459, 842747, 844043, 845333, 846589, 847883, 849179, 850481, 851761, 853057, 854363, 855671, 856969, 858269] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_42 : checkpointOK 900409 858269 [859577, 860887, 862187, 863497, 864811, 866123, 867431, 868741, 870059, 871349, 872659, 873979, 875299, 876619, 877939, 879259, 880573, 881899, 883217, 884537, 885839, 887171, 888499, 889829, 891161, 892481, 893797, 895133, 896453, 897781, 899069, 900409] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_43 : checkpointOK 943409 900409 [901751, 903079, 904399, 905719, 907063, 908381, 909697, 911039, 912367, 913709, 915053, 916387, 917737, 919081, 920419, 921761, 923107, 924463, 925823, 927167, 928513, 929869, 931213, 932567, 933931, 935261, 936619, 937969, 939317, 940669, 942041, 943409] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_44 : checkpointOK 987541 943409 [944777, 946133, 947509, 948877, 950251, 951623, 952997, 954377, 955729, 957109, 958487, 959869, 961243, 962627, 964009, 965369, 966751, 968141, 969533, 970909, 972277, 973669, 975053, 976447, 977831, 979229, 980621, 982021, 983407, 984761, 986149, 987541] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_45 : checkpointOK 1032617 987541 [988937, 990331, 991733, 993137, 994501, 995909, 997319, 998717, 1000121, 1001531, 1002931, 1004323, 1005709, 1007119, 1008517, 1009937, 1011359, 1012771, 1014193, 1015603, 1017011, 1018429, 1019857, 1021283, 1022701, 1024103, 1025513, 1026943, 1028333, 1029767, 1031189, 1032617] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_46 : checkpointOK 1078699 1032617 [1034029, 1035467, 1036883, 1038319, 1039733, 1041169, 1042609, 1044053, 1045493, 1046933, 1048367, 1049809, 1051247, 1052693, 1054133, 1055567, 1057019, 1058461, 1059893, 1061323, 1062779, 1064201, 1065643, 1067083, 1068517, 1069979, 1071439, 1072901, 1074361, 1075807, 1077233, 1078699] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_47 : checkpointOK 1125797 1078699 [1080143, 1081583, 1083037, 1084493, 1085957, 1087423, 1088851, 1090303, 1091777, 1093249, 1094711, 1096189, 1097669, 1099139, 1100611, 1102069, 1103549, 1105033, 1106509, 1107989, 1109477, 1110959, 1112413, 1113899, 1115381, 1116859, 1118339, 1119823, 1121317, 1122811, 1124303, 1125797] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_48 : checkpointOK 1173961 1125797 [1127297, 1128781, 1130281, 1131769, 1133263, 1134769, 1136237, 1137743, 1139249, 1140749, 1142243, 1143749, 1145227, 1146731, 1148219, 1149689, 1151203, 1152707, 1154221, 1155733, 1157251, 1158769, 1160287, 1161791, 1163311, 1164829, 1166329, 1167853, 1169381, 1170899, 1172429, 1173961] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_49 : checkpointOK 1223083 1173961 [1175483, 1177009, 1178537, 1180073, 1181581, 1183103, 1184609, 1186147, 1187687, 1189219, 1190753, 1192271, 1193783, 1195291, 1196837, 1198363, 1199909, 1201439, 1202987, 1204529, 1206071, 1207603, 1209151, 1210639, 1212191, 1213747, 1215301, 1216849, 1218401, 1219963, 1221523, 1223083] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_50 : checkpointOK 1273309 1223083 [1224637, 1226191, 1227719, 1229279, 1230829, 1232393, 1233949, 1235503, 1237063, 1238621, 1240193, 1241761, 1243337, 1244911, 1246489, 1248061, 1249631, 1251179, 1252751, 1254329, 1255913, 1257493, 1259077, 1260661, 1262237, 1263817, 1265393, 1266953, 1268537, 1270123, 1271717, 1273309] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_51 : checkpointOK 1324513 1273309 [1274899, 1276481, 1278047, 1279643, 1281229, 1282817, 1284383, 1285981, 1287569, 1289159, 1290719, 1292309, 1293917, 1295513, 1297123, 1298723, 1300333, 1301941, 1303553, 1305163, 1306777, 1308383, 1309999, 1311617, 1313237, 1314853, 1316437, 1318039, 1319651, 1321273, 1322897, 1324513] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_52 : checkpointOK 1376653 1324513 [1326137, 1327759, 1329379, 1330997, 1332589, 1334141, 1335751, 1337383, 1339003, 1340639, 1342277, 1343911, 1345549, 1347149, 1348769, 1350403, 1351997, 1353641, 1355281, 1356919, 1358561, 1360207, 1361849, 1363489, 1365139, 1366769, 1368401, 1370053, 1371703, 1373357, 1375013, 1376653] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_53 : checkpointOK 1429721 1376653 [1378301, 1379957, 1381613, 1383209, 1384861, 1386499, 1388161, 1389811, 1391479, 1393141, 1394777, 1396433, 1398091, 1399751, 1401409, 1403081, 1404749, 1406417, 1408087, 1409753, 1411433, 1413107, 1414741, 1416341, 1418023, 1419701, 1421351, 1423003, 1424681, 1426367, 1428041, 1429721] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_54 : checkpointOK 1484009 1429721 [1431389, 1433071, 1434757, 1436443, 1438123, 1439803, 1441471, 1443161, 1444823, 1446509, 1448207, 1449907, 1451609, 1453307, 1455011, 1456717, 1458409, 1460117, 1461821, 1463521, 1465231, 1466929, 1468639, 1470323, 1472033, 1473749, 1475443, 1477159, 1478863, 1480573, 1482293, 1484009] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_55 : checkpointOK 1539217 1484009 [1485721, 1487441, 1489157, 1490869, 1492577, 1494299, 1496009, 1497731, 1499447, 1501177, 1502909, 1504631, 1506359, 1508093, 1509779, 1511459, 1513163, 1514897, 1516633, 1518359, 1520083, 1521809, 1523551, 1525297, 1527041, 1528789, 1530523, 1532257, 1533977, 1535719, 1537469, 1539217] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_56 : checkpointOK 1595369 1539217 [1540969, 1542703, 1544449, 1546199, 1547951, 1549699, 1551449, 1553191, 1554913, 1556671, 1558423, 1560187, 1561919, 1563649, 1565413, 1567171, 1568933, 1570697, 1572443, 1574201, 1575961, 1577729, 1579469, 1581211, 1582981, 1584743, 1586513, 1588289, 1590049, 1591813, 1593593, 1595369] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_57 : checkpointOK 1652741 1595369 [1597153, 1598941, 1600727, 1602509, 1604299, 1606081, 1607873, 1609667, 1611451, 1613201, 1614989, 1616749, 1618537, 1620337, 1622081, 1623883, 1625677, 1627481, 1629281, 1631059, 1632853, 1634657, 1636463, 1638269, 1640077, 1641889, 1643701, 1645499, 1647311, 1649111, 1650923, 1652741] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_58 : checkpointOK 1711081 1652741 [1654547, 1656367, 1658161, 1659971, 1661789, 1663609, 1665427, 1667251, 1669061, 1670887, 1672663, 1674473, 1676303, 1678133, 1679963, 1681787, 1683601, 1685429, 1687247, 1689071, 1690901, 1692737, 1694573, 1696391, 1698233, 1700059, 1701901, 1703731, 1705549, 1707389, 1709233, 1711081] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_59 : checkpointOK 1770463 1711081 [1712929, 1714777, 1716623, 1718473, 1720321, 1722173, 1724029, 1725869, 1727717, 1729543, 1731397, 1733231, 1735067, 1736927, 1738783, 1740631, 1742497, 1744363, 1746211, 1748053, 1749911, 1751773, 1753637, 1755503, 1757363, 1759231, 1761107, 1762963, 1764839, 1766717, 1768597, 1770463] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_60 : checkpointOK 1830757 1770463 [1772341, 1774217, 1776097, 1777981, 1779857, 1781743, 1783619, 1785503, 1787393, 1789261, 1791121, 1792991, 1794841, 1796699, 1798591, 1800473, 1802363, 1804249, 1806143, 1808041, 1809937, 1811837, 1813741, 1815637, 1817539, 1819423, 1821331, 1823231, 1825141, 1827017, 1828903, 1830757] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_61 : checkpointOK 1892171 1830757 [1832669, 1834523, 1836437, 1838341, 1840259, 1842173, 1844093, 1846001, 1847903, 1849811, 1851727, 1853647, 1855549, 1857473, 1859387, 1861309, 1863229, 1865159, 1867079, 1868989, 1870919, 1872847, 1874767, 1876703, 1878641, 1880573, 1882471, 1884409, 1886351, 1888283, 1890227, 1892171] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_62 : checkpointOK 1954613 1892171 [1894117, 1896047, 1897991, 1899929, 1901857, 1903807, 1905737, 1907687, 1909637, 1911589, 1913539, 1915489, 1917431, 1919387, 1921327, 1923281, 1925243, 1927187, 1929149, 1931113, 1933049, 1935007, 1936969, 1938907, 1940849, 1942793, 1944763, 1946731, 1948703, 1950667, 1952641, 1954613] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_63 : checkpointOK 2018113 1954613 [1956589, 1958563, 1960531, 1962503, 1964483, 1966463, 1968427, 1970407, 1972381, 1974361, 1976347, 1978313, 1980301, 1982291, 1984271, 1986253, 1988243, 1990237, 1992227, 1994207, 1996177, 1998169, 2000153, 2002151, 2004137, 2006111, 2008103, 2010103, 2012093, 2014099, 2016107, 2018113] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_64 : checkpointOK 2082539 2018113 [2020091, 2022101, 2024111, 2026121, 2028121, 2030117, 2032133, 2034139, 2036143, 2038159, 2040173, 2042189, 2044201, 2046223, 2048243, 2050261, 2052217, 2054233, 2056253, 2058253, 2060273, 2062303, 2064329, 2066329, 2068361, 2070371, 2072393, 2074421, 2076449, 2078473, 2080501, 2082539] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_65 : checkpointOK 2098813 2082539 [2084569, 2086589, 2088631, 2090651, 2092693, 2094737, 2096777, 2098813] = true := by decide +kernel

private theorem finiteCover {p : ℕ} (hl : 3 ≤ p) (hr : p < 2097152) :
    ∃ r : ℕ, r.Prime ∧ p < r ∧ (r-p-1)^2+4 < 2*p := by
  by_cases hc_33 : p < 525043
  · by_cases hc_16 : p < 119159
    · by_cases hc_8 : p < 28387
      · by_cases hc_4 : p < 6737
        · by_cases hc_2 : p < 1627
          · by_cases hc_1 : p < 409
            · exact covered check_0 (by omega) (by omega)
            · exact covered check_1 (by omega) (by omega)
          · by_cases hc_3 : p < 3727
            · exact covered check_2 (by omega) (by omega)
            · exact covered check_3 (by omega) (by omega)
        · by_cases hc_6 : p < 15569
          · by_cases hc_5 : p < 10711
            · exact covered check_4 (by omega) (by omega)
            · exact covered check_5 (by omega) (by omega)
          · by_cases hc_7 : p < 21467
            · exact covered check_6 (by omega) (by omega)
            · exact covered check_7 (by omega) (by omega)
      · by_cases hc_12 : p < 65731
        · by_cases hc_10 : p < 45013
          · by_cases hc_9 : p < 36191
            · exact covered check_8 (by omega) (by omega)
            · exact covered check_9 (by omega) (by omega)
          · by_cases hc_11 : p < 54877
            · exact covered check_10 (by omega) (by omega)
            · exact covered check_11 (by omega) (by omega)
        · by_cases hc_14 : p < 90481
          · by_cases hc_13 : p < 77621
            · exact covered check_12 (by omega) (by omega)
            · exact covered check_13 (by omega) (by omega)
          · by_cases hc_15 : p < 104323
            · exact covered check_14 (by omega) (by omega)
            · exact covered check_15 (by omega) (by omega)
    · by_cases hc_24 : p < 274103
      · by_cases hc_20 : p < 188633
        · by_cases hc_18 : p < 151883
          · by_cases hc_17 : p < 135019
            · exact covered check_16 (by omega) (by omega)
            · exact covered check_17 (by omega) (by omega)
          · by_cases hc_19 : p < 169753
            · exact covered check_18 (by omega) (by omega)
            · exact covered check_19 (by omega) (by omega)
        · by_cases hc_22 : p < 229321
          · by_cases hc_21 : p < 208409
            · exact covered check_20 (by omega) (by omega)
            · exact covered check_21 (by omega) (by omega)
          · by_cases hc_23 : p < 251203
            · exact covered check_22 (by omega) (by omega)
            · exact covered check_23 (by omega) (by omega)
      · by_cases hc_28 : p < 375481
        · by_cases hc_26 : p < 322807
          · by_cases hc_25 : p < 297893
            · exact covered check_24 (by omega) (by omega)
            · exact covered check_25 (by omega) (by omega)
          · by_cases hc_27 : p < 348587
            · exact covered check_26 (by omega) (by omega)
            · exact covered check_27 (by omega) (by omega)
        · by_cases hc_30 : p < 432251
          · by_cases hc_29 : p < 403339
            · exact covered check_28 (by omega) (by omega)
            · exact covered check_29 (by omega) (by omega)
          · by_cases hc_31 : p < 462149
            · exact covered check_30 (by omega) (by omega)
            · by_cases hc_32 : p < 493049
              · exact covered check_31 (by omega) (by omega)
              · exact covered check_32 (by omega) (by omega)
  · by_cases hc_49 : p < 1173961
    · by_cases hc_41 : p < 817169
      · by_cases hc_37 : p < 663097
        · by_cases hc_35 : p < 592073
          · by_cases hc_34 : p < 558067
            · exact covered check_33 (by omega) (by omega)
            · exact covered check_34 (by omega) (by omega)
          · by_cases hc_36 : p < 627017
            · exact covered check_35 (by omega) (by omega)
            · exact covered check_36 (by omega) (by omega)
        · by_cases hc_39 : p < 738173
          · by_cases hc_38 : p < 700109
            · exact covered check_37 (by omega) (by omega)
            · exact covered check_38 (by omega) (by omega)
          · by_cases hc_40 : p < 777181
            · exact covered check_39 (by omega) (by omega)
            · exact covered check_40 (by omega) (by omega)
      · by_cases hc_45 : p < 987541
        · by_cases hc_43 : p < 900409
          · by_cases hc_42 : p < 858269
            · exact covered check_41 (by omega) (by omega)
            · exact covered check_42 (by omega) (by omega)
          · by_cases hc_44 : p < 943409
            · exact covered check_43 (by omega) (by omega)
            · exact covered check_44 (by omega) (by omega)
        · by_cases hc_47 : p < 1078699
          · by_cases hc_46 : p < 1032617
            · exact covered check_45 (by omega) (by omega)
            · exact covered check_46 (by omega) (by omega)
          · by_cases hc_48 : p < 1125797
            · exact covered check_47 (by omega) (by omega)
            · exact covered check_48 (by omega) (by omega)
    · by_cases hc_57 : p < 1595369
      · by_cases hc_53 : p < 1376653
        · by_cases hc_51 : p < 1273309
          · by_cases hc_50 : p < 1223083
            · exact covered check_49 (by omega) (by omega)
            · exact covered check_50 (by omega) (by omega)
          · by_cases hc_52 : p < 1324513
            · exact covered check_51 (by omega) (by omega)
            · exact covered check_52 (by omega) (by omega)
        · by_cases hc_55 : p < 1484009
          · by_cases hc_54 : p < 1429721
            · exact covered check_53 (by omega) (by omega)
            · exact covered check_54 (by omega) (by omega)
          · by_cases hc_56 : p < 1539217
            · exact covered check_55 (by omega) (by omega)
            · exact covered check_56 (by omega) (by omega)
      · by_cases hc_61 : p < 1830757
        · by_cases hc_59 : p < 1711081
          · by_cases hc_58 : p < 1652741
            · exact covered check_57 (by omega) (by omega)
            · exact covered check_58 (by omega) (by omega)
          · by_cases hc_60 : p < 1770463
            · exact covered check_59 (by omega) (by omega)
            · exact covered check_60 (by omega) (by omega)
        · by_cases hc_63 : p < 1954613
          · by_cases hc_62 : p < 1892171
            · exact covered check_61 (by omega) (by omega)
            · exact covered check_62 (by omega) (by omega)
          · by_cases hc_64 : p < 2018113
            · exact covered check_63 (by omega) (by omega)
            · by_cases hc_65 : p < 2082539
              · exact covered check_64 (by omega) (by omega)
              · exact covered check_65 (by omega) (by omega)

open Nat OMA.S_oeis_a362527 OMA.R_oeis_a362527_R2

theorem OMA.solution : OMA.R_oeis_a362527_R2.H1 := by
  intro k g hg htwo hmax
  let p := nth Nat.Prime k
  let q := nth Nat.Prime (k+1)
  have hlt : p < q := nth_strictMono infinite_setOfPred_prime (Nat.lt_succ_self k)
  have hp := prime_nth_prime k
  have hh : g = q-p := hg
  have ub := quadratic_bound (n := g-1) (by omega)
  change a (g-1) < p
  by_cases big : 2097152 ≤ p
  · have sq := Nat.pow_le_pow_left (by omega : g-1 ≤ 2047) 2
    norm_num at sq
    omega
  · have lo : 3 ≤ p := by
      have hp' : 2 ≤ p := hp.two_le
      by_contra! small
      have hq3 : 3 < q := by omega
      have hbad := le_nth_of_lt_nth_succ (p := Nat.Prime) hq3 Nat.prime_three
      change 3 ≤ p at hbad
      omega
    obtain ⟨r, prime, hr, bound⟩ := finiteCover lo (by omega)
    have qr : q ≤ r := by
      by_contra! before
      exact hr.not_ge (le_nth_of_lt_nth_succ before prime)
    have hs := Nat.pow_le_pow_left (by omega : g-1 ≤ r-p-1) 2
    omega
