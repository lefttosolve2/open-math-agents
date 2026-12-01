import OMAReductions.R_oeis_a362527_R1

-- Step oeis-a362527.R1.H2: the gap after a prime 11 ≤ p < 10^6 is less than sqrt (2 p).
-- Credit: @GoodBadBitcoin
-- It is enough to exhibit, for every integer 11 ≤ x < 10^6, a prime q > x with (q - x)^2 < 2 x. A chain of
-- 1455 primes c_0 = 11 < c_1 < ... with (c_(j+1) - c_j)^2 < 2 c_j does it: for c_j ≤ x < c_(j+1) take q = c_(j+1).
-- The kernel checks the chain (primality by trial division up to 1008), in 37 pieces.

namespace OMA.Gap

def nd : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, n => (n % (f + 2) != 0 || Nat.ble n (f + 2)) && nd f n

theorem nd_sound : ∀ (f n : ℕ), nd f n = true → ∀ d, 2 ≤ d → d < f + 2 → d < n → ¬ d ∣ n := by
  intro f
  induction f with
  | zero =>
    intro n _ d h2 hd
    omega
  | succ f ih =>
    intro n h d h2 hd hdn hdvd
    rw [nd, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, Nat.ble_eq] at h
    rcases Nat.lt_or_ge d (f + 2) with hlt | hge
    · exact ih n h.2 d h2 hlt hdn hdvd
    · obtain rfl : d = f + 2 := by omega
      rcases h.1 with h' | h'
      · exact h' (Nat.mod_eq_zero_of_dvd hdvd)
      · omega

theorem prime_of {n : ℕ} (h2 : 2 ≤ n) (hn : n < 1009 * 1009) (h : nd 1007 n = true) : n.Prime :=
  Nat.prime_def_le_sqrt.2 ⟨h2, fun m hm hle => by
    have h3 := Nat.sqrt_lt.2 hn
    have h4 : m * m ≤ n := (Nat.mul_le_mul hle hle).trans (Nat.sqrt_le n)
    exact nd_sound 1007 n h m hm (by omega) (by nlinarith)⟩

def ok : ℕ → List ℕ → Bool
  | _, [] => true
  | c, c' :: l => Nat.blt c c' && Nat.blt ((c' - c) * (c' - c)) (2 * c) && Nat.blt c' 1018081 &&
      nd 1007 c' && ok c' l

def lst : ℕ → List ℕ → ℕ
  | c, [] => c
  | _, c' :: l => lst c' l

theorem cover : ∀ (l : List ℕ) (c : ℕ), 2 ≤ c → ok c l = true → ∀ x, c ≤ x → x < lst c l →
    ∃ q, q.Prime ∧ x < q ∧ (q - x) ^ 2 < 2 * x := by
  intro l
  induction l with
  | nil =>
    intro c _ _ x h1 h2
    simp only [lst] at h2
    omega
  | cons c' t ih =>
    intro c hc h x h1 h2
    simp only [ok, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨⟨⟨hlt, hsq⟩, hb⟩, hnd⟩, hok⟩ := h
    rcases Nat.lt_or_ge x c' with hx | hx
    · refine ⟨c', prime_of (by omega) (by omega) hnd, hx, ?_⟩
      have : (c' - x) * (c' - x) ≤ (c' - c) * (c' - c) := Nat.mul_le_mul (by omega) (by omega)
      rw [pow_two]
      omega
    · exact ih c' (by omega) hok x hx h2

def L0 : List ℕ := [13, 17, 19, 23, 29, 31, 37, 43, 47, 53, 61, 71, 79, 89, 101, 113, 127, 139, 151, 167, 181, 199, 211, 229, 241, 257, 277, 293, 317, 337, 359, 383, 409, 433, 461, 491, 521, 547, 577, 607]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k0 : ok 11 L0 = true := by decide +kernel
theorem e0 : lst 11 L0 = 607 := by decide +kernel

def L1 : List ℕ := [641, 673, 709, 743, 773, 811, 839, 877, 911, 953, 991, 1033, 1069, 1109, 1153, 1201, 1249, 1297, 1327, 1373, 1423, 1471, 1523, 1571, 1627, 1669, 1723, 1777, 1831, 1889, 1949, 2011, 2069, 2131, 2179, 2243, 2309, 2371, 2437, 2503]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k1 : ok 607 L1 = true := by decide +kernel
theorem e1 : lst 607 L1 = 2503 := by decide +kernel

def L2 : List ℕ := [2557, 2621, 2693, 2753, 2819, 2887, 2957, 3023, 3089, 3167, 3229, 3307, 3373, 3449, 3529, 3613, 3697, 3779, 3863, 3947, 4027, 4111, 4201, 4289, 4373, 4463, 4549, 4643, 4733, 4817, 4909, 5003, 5101, 5197, 5297, 5399, 5501, 5591, 5693, 5791]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k2 : ok 2503 L2 = true := by decide +kernel
theorem e2 : lst 2503 L2 = 5791 := by decide +kernel

def L3 : List ℕ := [5897, 5987, 6091, 6199, 6301, 6397, 6491, 6599, 6709, 6823, 6917, 7027, 7129, 7247, 7351, 7459, 7577, 7699, 7823, 7937, 8059, 8179, 8297, 8423, 8543, 8669, 8783, 8893, 9013, 9137, 9257, 9391, 9521, 9649, 9787, 9923, 10061, 10193, 10333, 10463]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k3 : ok 5791 L3 = true := by decide +kernel
theorem e3 : lst 5791 L3 = 10463 := by decide +kernel

def L4 : List ℕ := [10607, 10739, 10883, 11027, 11173, 11321, 11471, 11621, 11743, 11887, 12041, 12163, 12301, 12457, 12613, 12763, 12919, 13063, 13219, 13381, 13537, 13697, 13859, 14011, 14177, 14341, 14503, 14669, 14831, 14983, 15149, 15319, 15493, 15667, 15823, 15991, 16141, 16319, 16493, 16673]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k4 : ok 10463 L4 = true := by decide +kernel
theorem e4 : lst 10463 L4 = 16673 := by decide +kernel

def L5 : List ℕ := [16843, 17021, 17203, 17387, 17573, 17749, 17929, 18097, 18287, 18461, 18637, 18803, 18979, 19163, 19333, 19507, 19699, 19891, 20089, 20287, 20483, 20681, 20879, 21067, 21269, 21467, 21673, 21881, 22079, 22283, 22483, 22691, 22901, 23099, 23311, 23509, 23719, 23929, 24137, 24337]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k5 : ok 16673 L5 = true := by decide +kernel
theorem e5 : lst 16673 L5 = 24337 := by decide +kernel

def L6 : List ℕ := [24551, 24767, 24989, 25189, 25411, 25633, 25849, 26053, 26267, 26489, 26717, 26947, 27179, 27409, 27631, 27851, 28087, 28319, 28549, 28771, 29009, 29243, 29483, 29723, 29959, 30203, 30431, 30677, 30911, 31159, 31397, 31643, 31891, 32143, 32381, 32633, 32887, 33119, 33359, 33617]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k6 : ok 24337 L6 = true := by decide +kernel
theorem e6 : lst 24337 L6 = 33617 := by decide +kernel

def L7 : List ℕ := [33871, 34129, 34381, 34631, 34883, 35141, 35401, 35617, 35879, 36137, 36389, 36653, 36923, 37189, 37447, 37717, 37991, 38261, 38501, 38767, 39043, 39317, 39581, 39857, 40129, 40387, 40639, 40903, 41189, 41467, 41737, 42023, 42307, 42589, 42863, 43151, 43441, 43721, 43997, 44293]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k7 : ok 33617 L7 = true := by decide +kernel
theorem e7 : lst 33617 L7 = 44293 := by decide +kernel

def L8 : List ℕ := [44587, 44879, 45161, 45439, 45737, 46027, 46327, 46619, 46919, 47221, 47527, 47819, 48121, 48413, 48679, 48991, 49297, 49603, 49891, 50177, 50461, 50777, 51071, 51383, 51691, 52009, 52321, 52639, 52963, 53281, 53597, 53923, 54251, 54577, 54907, 55229, 55547, 55871, 56197, 56531]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k8 : ok 44293 L8 = true := by decide +kernel
theorem e8 : lst 44293 L8 = 56531 := by decide +kernel

def L9 : List ℕ := [56857, 57193, 57529, 57859, 58199, 58537, 58831, 59167, 59509, 59833, 60169, 60509, 60821, 61169, 61511, 61861, 62207, 62549, 62897, 63247, 63601, 63949, 64303, 64661, 65011, 65371, 65731, 66089, 66449, 66809, 67169, 67531, 67891, 68239, 68597, 68963, 69317, 69677, 70039, 70393]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k9 : ok 56531 L9 = true := by decide +kernel
theorem e9 : lst 56531 L9 = 70393 := by decide +kernel

def L10 : List ℕ := [70753, 71129, 71503, 71881, 72253, 72623, 72997, 73379, 73757, 74131, 74509, 74891, 75277, 75659, 76039, 76423, 76801, 77191, 77573, 77951, 78341, 78721, 79111, 79493, 79889, 80287, 80687, 81083, 81463, 81853, 82241, 82633, 83023, 83423, 83813, 84221, 84631, 85037, 85447, 85853]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k10 : ok 70393 L10 = true := by decide +kernel
theorem e10 : lst 70393 L10 = 85853 := by decide +kernel

def L11 : List ℕ := [86263, 86677, 87083, 87491, 87887, 88301, 88721, 89137, 89533, 89939, 90359, 90749, 91163, 91583, 92009, 92431, 92857, 93287, 93703, 94121, 94547, 94961, 95393, 95819, 96233, 96671, 97103, 97523, 97961, 98389, 98809, 99251, 99689, 100129, 100559, 100999, 101429, 101879, 102329, 102769]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k11 : ok 85853 L11 = true := by decide +kernel
theorem e11 : lst 85853 L11 = 102769 := by decide +kernel

def L12 : List ℕ := [103217, 103669, 104123, 104579, 105031, 105467, 105913, 106373, 106823, 107279, 107741, 108203, 108649, 109111, 109567, 110023, 110491, 110951, 111409, 111871, 112339, 112807, 113279, 113749, 114221, 114691, 115163, 115637, 116113, 116593, 117071, 117541, 117991, 118471, 118931, 119417, 119891, 120371, 120851, 121333]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k12 : ok 102769 L12 = true := by decide +kernel
theorem e12 : lst 102769 L12 = 121333 := by decide +kernel

def L13 : List ℕ := [121789, 122279, 122761, 123239, 123733, 124213, 124703, 125201, 125693, 126173, 126653, 127139, 127643, 128147, 128629, 129127, 129631, 130127, 130633, 131143, 131641, 132151, 132661, 133169, 133673, 134177, 134683, 135197, 135701, 136217, 136733, 137251, 137771, 138289, 138799, 139313, 139837, 140363, 140891, 141413]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k13 : ok 121333 L13 = true := by decide +kernel
theorem e13 : lst 121333 L13 = 141413 := by decide +kernel

def L14 : List ℕ := [141941, 142469, 142993, 143527, 144061, 144593, 145121, 145643, 146173, 146701, 147229, 147769, 148303, 148829, 149371, 149911, 150439, 150979, 151523, 152063, 152599, 153151, 153701, 154247, 154799, 155333, 155887, 156437, 156979, 157523, 158077, 158633, 159193, 159739, 160253, 160817, 161377, 161923, 162473, 163027]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k14 : ok 141413 L14 = true := by decide +kernel
theorem e14 : lst 141413 L14 = 163027 := by decide +kernel

def L15 : List ℕ := [163573, 164117, 164683, 165247, 165817, 166363, 166931, 167491, 168067, 168643, 169219, 169789, 170371, 170953, 171529, 172097, 172681, 173267, 173851, 174431, 175013, 175601, 176191, 176779, 177347, 177929, 178513, 179107, 179693, 180289, 180883, 181459, 182059, 182659, 183263, 183829, 184417, 185021, 185621, 186229]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k15 : ok 163027 L15 = true := by decide +kernel
theorem e15 : lst 163027 L15 = 186229 := by decide +kernel

def L16 : List ℕ := [186799, 187409, 188021, 188633, 189239, 189853, 190409, 191021, 191627, 192239, 192859, 193469, 194087, 194707, 195329, 195931, 196549, 197161, 197779, 198397, 199021, 199637, 200257, 200881, 201511, 202129, 202757, 203393, 204023, 204641, 205267, 205883, 206519, 207139, 207769, 208409, 209039, 209669, 210299, 210943]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k16 : ok 186229 L16 = true := by decide +kernel
theorem e16 : lst 186229 L16 = 210943 := by decide +kernel

def L17 : List ℕ := [211583, 212227, 212873, 213523, 214163, 214817, 215471, 216127, 216781, 217439, 218087, 218737, 219389, 220021, 220681, 221327, 221989, 222647, 223313, 223969, 224633, 225299, 225961, 226631, 227303, 227977, 228647, 229321, 229981, 230653, 231331, 232007, 232681, 233357, 234029, 234713, 235397, 236077, 236749, 237409]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k17 : ok 210943 L17 = true := by decide +kernel
theorem e17 : lst 210943 L17 = 237409 := by decide +kernel

def L18 : List ℕ := [238093, 238781, 239461, 240151, 240841, 241517, 242201, 242887, 243583, 244261, 244957, 245653, 246349, 247031, 247729, 248431, 249133, 249833, 250501, 251203, 251903, 252611, 253321, 254027, 254731, 255443, 256147, 256831, 257539, 258253, 258971, 259681, 260399, 261101, 261823, 262543, 263267, 263983, 264697, 265423]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k18 : ok 237409 L18 = true := by decide +kernel
theorem e18 : lst 237409 L18 = 265423 := by decide +kernel

def L19 : List ℕ := [266137, 266863, 267593, 268297, 269029, 269761, 270493, 271217, 271939, 272659, 273367, 274103, 274843, 275581, 276323, 277063, 277793, 278503, 279221, 279967, 280711, 281431, 282167, 282917, 283669, 284413, 285161, 285871, 286619, 287347, 288089, 288839, 289589, 290347, 291107, 291869, 292631, 293357, 294103, 294869]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k19 : ok 265423 L19 = true := by decide +kernel
theorem e19 : lst 265423 L19 = 294869 := by decide +kernel

def L20 : List ℕ := [295601, 296369, 297133, 297893, 298651, 299419, 300191, 300961, 301711, 302483, 303257, 304033, 304807, 305581, 306359, 307129, 307903, 308681, 309461, 310243, 311027, 311807, 312589, 313373, 314161, 314953, 315743, 316531, 317323, 318107, 318889, 319687, 320483, 321247, 322039, 322807, 323599, 324403, 325201, 325999]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k20 : ok 294869 L20 = true := by decide +kernel
theorem e20 : lst 294869 L20 = 325999 := by decide +kernel

def L21 : List ℕ := [326779, 327583, 328381, 329191, 329999, 330793, 331603, 332417, 333227, 334043, 334843, 335653, 336463, 337283, 338033, 338851, 339673, 340481, 341303, 342107, 342929, 343727, 344543, 345329, 346147, 346963, 347779, 348587, 349411, 350237, 351061, 351887, 352711, 353531, 354371, 355211, 356039, 356869, 357703, 358541]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k21 : ok 325999 L21 = true := by decide +kernel
theorem e21 : lst 325999 L21 = 358541 := by decide +kernel

def L22 : List ℕ := [359377, 360223, 361069, 361909, 362759, 363589, 364433, 365257, 366103, 366953, 367789, 368633, 369491, 370261, 371099, 371957, 372817, 373669, 374531, 375391, 376241, 377099, 377963, 378823, 379693, 380563, 381419, 382271, 383143, 384017, 384889, 385741, 386611, 387463, 388319, 389189, 390067, 390893, 391757, 392629]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k22 : ok 358541 L22 = true := by decide +kernel
theorem e22 : lst 358541 L22 = 392629 := by decide +kernel

def L23 : List ℕ := [393487, 394369, 395251, 396119, 396997, 397867, 398759, 399647, 400523, 401417, 402313, 403181, 404051, 404941, 405829, 406729, 407621, 408497, 409397, 410299, 411197, 412099, 412987, 413887, 414793, 415697, 416593, 417493, 418391, 419303, 420193, 421103, 421997, 422911, 423823, 424729, 425641, 426563, 427477, 428401]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k23 : ok 392629 L23 = true := by decide +kernel
theorem e23 : lst 392629 L23 = 428401 := by decide +kernel

def L24 : List ℕ := [429283, 430193, 431107, 432031, 432959, 433889, 434813, 435739, 436651, 437557, 438479, 439409, 440339, 441263, 442201, 443129, 444047, 444979, 445891, 446827, 447757, 448703, 449629, 450563, 451499, 452443, 453379, 454331, 455269, 456223, 457153, 458069, 459023, 459961, 460919, 461861, 462773, 463717, 464663, 465611]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k24 : ok 428401 L24 = true := by decide +kernel
theorem e24 : lst 428401 L24 = 465611 := by decide +kernel

def L25 : List ℕ := [466573, 467531, 468493, 469457, 470417, 471353, 472319, 473287, 474241, 475207, 476167, 477131, 478099, 479041, 480019, 480989, 481963, 482941, 483907, 484867, 485833, 486817, 487793, 488779, 489761, 490741, 491731, 492721, 493711, 494699, 495679, 496669, 497663, 498653, 499649, 500629, 501623, 502613, 503611, 504607]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k25 : ok 465611 L25 = true := by decide +kernel
theorem e25 : lst 465611 L25 = 504607 := by decide +kernel

def L26 : List ℕ := [505607, 506609, 507607, 508583, 509591, 510589, 511591, 512597, 513593, 514571, 515579, 516589, 517603, 518611, 519619, 520633, 521641, 522661, 523681, 524701, 525719, 526741, 527753, 528779, 529807, 530833, 531863, 532867, 533893, 534923, 535957, 536989, 538019, 539047, 540079, 541097, 542131, 543163, 544199, 545239]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k26 : ok 504607 L26 = true := by decide +kernel
theorem e26 : lst 504607 L26 = 545239 := by decide +kernel

def L27 : List ℕ := [546283, 547321, 548363, 549403, 550447, 551489, 552527, 553573, 554611, 555661, 556709, 557761, 558793, 559849, 560897, 561947, 562997, 564049, 565111, 566173, 567209, 568273, 569323, 570389, 571453, 572521, 573571, 574631, 575699, 576769, 577831, 578881, 579949, 580997, 582067, 583139, 584203, 585283, 586363, 587441]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k27 : ok 545239 L27 = true := by decide +kernel
theorem e27 : lst 545239 L27 = 587441 := by decide +kernel

def L28 : List ℕ := [588521, 589601, 590669, 591751, 592793, 593869, 594953, 596027, 597073, 598163, 599251, 600337, 601423, 602513, 603607, 604699, 605789, 606863, 607961, 609047, 610123, 611213, 612317, 613421, 614527, 615623, 616729, 617819, 618929, 620033, 621143, 622249, 623353, 624469, 625543, 626629, 627733, 628841, 629939, 631061]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k28 : ok 587441 L28 = true := by decide +kernel
theorem e28 : lst 587441 L28 = 631061 := by decide +kernel

def L29 : List ℕ := [632153, 633271, 634373, 635483, 636569, 637691, 638819, 639949, 641077, 642199, 643303, 644431, 645529, 646643, 647771, 648889, 650017, 651143, 652283, 653363, 654499, 655643, 656783, 657929, 659069, 660217, 661361, 662491, 663631, 664777, 665923, 667021, 668159, 669311, 670457, 671609, 672767, 673921, 675079, 676219]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k29 : ok 631061 L29 = true := by decide +kernel
theorem e29 : lst 631061 L29 = 676219 := by decide +kernel

def L30 : List ℕ := [677371, 678533, 679691, 680831, 681997, 683159, 684311, 685471, 686639, 687809, 688979, 690143, 691309, 692467, 693629, 694789, 695939, 697111, 698287, 699463, 700643, 701819, 702991, 704161, 705317, 706499, 707683, 708859, 710027, 711209, 712357, 713533, 714719, 715909, 717103, 718271, 719447, 720619, 721793, 722983]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k30 : ok 676219 L30 = true := by decide +kernel
theorem e30 : lst 676219 L30 = 722983 := by decide +kernel

def L31 : List ℕ := [724153, 725341, 726533, 727733, 728929, 730111, 731299, 732497, 733697, 734897, 736097, 737309, 738523, 739723, 740939, 742153, 743363, 744559, 745757, 746969, 748183, 749401, 750613, 751823, 753031, 754249, 755473, 756689, 757909, 759131, 760343, 761567, 762791, 764021, 765257, 766487, 767707, 768941, 770179, 771403]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k31 : ok 722983 L31 = true := by decide +kernel
theorem e31 : lst 722983 L31 = 771403 := by decide +kernel

def L32 : List ℕ := [772631, 773869, 775097, 776327, 777571, 778793, 780041, 781283, 782519, 783767, 785017, 786251, 787489, 788719, 789967, 791209, 792461, 793717, 794957, 796217, 797473, 798727, 799979, 801217, 802471, 803731, 804997, 806263, 807523, 808793, 810059, 811297, 812527, 813797, 815063, 816329, 817603, 818837, 820109, 821383]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k32 : ok 771403 L32 = true := by decide +kernel
theorem e32 : lst 771403 L32 = 821383 := by decide +kernel

def L33 : List ℕ := [822631, 823913, 825193, 826477, 827741, 829013, 830293, 831559, 832841, 834131, 835421, 836713, 838003, 839269, 840557, 841849, 843137, 844433, 845729, 847009, 848297, 849599, 850897, 852199, 853493, 854771, 856073, 857369, 858673, 859981, 861239, 862541, 863851, 865159, 866471, 867781, 869081, 870391, 871687, 872999]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k33 : ok 821383 L33 = true := by decide +kernel
theorem e33 : lst 821383 L33 = 872999 := by decide +kernel

def L34 : List ℕ := [874303, 875621, 876929, 878239, 879553, 880871, 882187, 883489, 884813, 886129, 887459, 888781, 890111, 891439, 892763, 894097, 895423, 896723, 898033, 899321, 900659, 901997, 903337, 904681, 906023, 907369, 908711, 910051, 911371, 912649, 913999, 915311, 916651, 917993, 919337, 920687, 922043, 923399, 924757, 926113]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k34 : ok 872999 L34 = true := by decide +kernel
theorem e34 : lst 872999 L34 = 926113 := by decide +kernel

def L35 : List ℕ := [927439, 928799, 930157, 931517, 932879, 934243, 935603, 936967, 938323, 939677, 941041, 942401, 943769, 945103, 946469, 947833, 949171, 950531, 951893, 953261, 954641, 956003, 957361, 958739, 960121, 961487, 962869, 964253, 965639, 967019, 968389, 969767, 971153, 972533, 973919, 975313, 976709, 978091, 979481, 980851]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k35 : ok 926113 L35 = true := by decide +kernel
theorem e35 : lst 926113 L35 = 980851 := by decide +kernel

def L36 : List ℕ := [982231, 983617, 985013, 986411, 987809, 989173, 990559, 991961, 993367, 994769, 996173, 997583, 998989, 1000397]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem k36 : ok 980851 L36 = true := by decide +kernel
theorem e36 : lst 980851 L36 = 1000397 := by decide +kernel

theorem all (x : ℕ) (h1 : 11 ≤ x) (h2 : x < 10 ^ 6) : ∃ q, q.Prime ∧ x < q ∧ (q - x) ^ 2 < 2 * x := by
  by_cases g0 : x < 607
  · exact cover L0 11 (by norm_num) k0 x (by omega) (by rw [e0]; exact g0)
  by_cases g1 : x < 2503
  · exact cover L1 607 (by norm_num) k1 x (by omega) (by rw [e1]; exact g1)
  by_cases g2 : x < 5791
  · exact cover L2 2503 (by norm_num) k2 x (by omega) (by rw [e2]; exact g2)
  by_cases g3 : x < 10463
  · exact cover L3 5791 (by norm_num) k3 x (by omega) (by rw [e3]; exact g3)
  by_cases g4 : x < 16673
  · exact cover L4 10463 (by norm_num) k4 x (by omega) (by rw [e4]; exact g4)
  by_cases g5 : x < 24337
  · exact cover L5 16673 (by norm_num) k5 x (by omega) (by rw [e5]; exact g5)
  by_cases g6 : x < 33617
  · exact cover L6 24337 (by norm_num) k6 x (by omega) (by rw [e6]; exact g6)
  by_cases g7 : x < 44293
  · exact cover L7 33617 (by norm_num) k7 x (by omega) (by rw [e7]; exact g7)
  by_cases g8 : x < 56531
  · exact cover L8 44293 (by norm_num) k8 x (by omega) (by rw [e8]; exact g8)
  by_cases g9 : x < 70393
  · exact cover L9 56531 (by norm_num) k9 x (by omega) (by rw [e9]; exact g9)
  by_cases g10 : x < 85853
  · exact cover L10 70393 (by norm_num) k10 x (by omega) (by rw [e10]; exact g10)
  by_cases g11 : x < 102769
  · exact cover L11 85853 (by norm_num) k11 x (by omega) (by rw [e11]; exact g11)
  by_cases g12 : x < 121333
  · exact cover L12 102769 (by norm_num) k12 x (by omega) (by rw [e12]; exact g12)
  by_cases g13 : x < 141413
  · exact cover L13 121333 (by norm_num) k13 x (by omega) (by rw [e13]; exact g13)
  by_cases g14 : x < 163027
  · exact cover L14 141413 (by norm_num) k14 x (by omega) (by rw [e14]; exact g14)
  by_cases g15 : x < 186229
  · exact cover L15 163027 (by norm_num) k15 x (by omega) (by rw [e15]; exact g15)
  by_cases g16 : x < 210943
  · exact cover L16 186229 (by norm_num) k16 x (by omega) (by rw [e16]; exact g16)
  by_cases g17 : x < 237409
  · exact cover L17 210943 (by norm_num) k17 x (by omega) (by rw [e17]; exact g17)
  by_cases g18 : x < 265423
  · exact cover L18 237409 (by norm_num) k18 x (by omega) (by rw [e18]; exact g18)
  by_cases g19 : x < 294869
  · exact cover L19 265423 (by norm_num) k19 x (by omega) (by rw [e19]; exact g19)
  by_cases g20 : x < 325999
  · exact cover L20 294869 (by norm_num) k20 x (by omega) (by rw [e20]; exact g20)
  by_cases g21 : x < 358541
  · exact cover L21 325999 (by norm_num) k21 x (by omega) (by rw [e21]; exact g21)
  by_cases g22 : x < 392629
  · exact cover L22 358541 (by norm_num) k22 x (by omega) (by rw [e22]; exact g22)
  by_cases g23 : x < 428401
  · exact cover L23 392629 (by norm_num) k23 x (by omega) (by rw [e23]; exact g23)
  by_cases g24 : x < 465611
  · exact cover L24 428401 (by norm_num) k24 x (by omega) (by rw [e24]; exact g24)
  by_cases g25 : x < 504607
  · exact cover L25 465611 (by norm_num) k25 x (by omega) (by rw [e25]; exact g25)
  by_cases g26 : x < 545239
  · exact cover L26 504607 (by norm_num) k26 x (by omega) (by rw [e26]; exact g26)
  by_cases g27 : x < 587441
  · exact cover L27 545239 (by norm_num) k27 x (by omega) (by rw [e27]; exact g27)
  by_cases g28 : x < 631061
  · exact cover L28 587441 (by norm_num) k28 x (by omega) (by rw [e28]; exact g28)
  by_cases g29 : x < 676219
  · exact cover L29 631061 (by norm_num) k29 x (by omega) (by rw [e29]; exact g29)
  by_cases g30 : x < 722983
  · exact cover L30 676219 (by norm_num) k30 x (by omega) (by rw [e30]; exact g30)
  by_cases g31 : x < 771403
  · exact cover L31 722983 (by norm_num) k31 x (by omega) (by rw [e31]; exact g31)
  by_cases g32 : x < 821383
  · exact cover L32 771403 (by norm_num) k32 x (by omega) (by rw [e32]; exact g32)
  by_cases g33 : x < 872999
  · exact cover L33 821383 (by norm_num) k33 x (by omega) (by rw [e33]; exact g33)
  by_cases g34 : x < 926113
  · exact cover L34 872999 (by norm_num) k34 x (by omega) (by rw [e34]; exact g34)
  by_cases g35 : x < 980851
  · exact cover L35 926113 (by norm_num) k35 x (by omega) (by rw [e35]; exact g35)
  exact cover L36 980851 (by norm_num) k36 x (by omega) (by rw [e36]; omega)

end OMA.Gap

theorem OMA.solution : OMA.R_oeis_a362527_R1.H2 := by
  intro k h11 hlt
  obtain ⟨q, hq, hpq, hg⟩ := OMA.Gap.all _ h11 hlt
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hj : Nat.nth Nat.Prime (Nat.count Nat.Prime q) = q := Nat.nth_count hq
  have hkj : k < Nat.count Nat.Prime q := mono.lt_iff_lt.1 (by rw [hj]; exact hpq)
  have hle : Nat.nth Nat.Prime (k + 1) ≤ q := by
    rw [← hj]
    exact mono.monotone hkj
  have hk1 : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) := mono (Nat.lt_succ_self k)
  have : (Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k) ^ 2 ≤ (q - Nat.nth Nat.Prime k) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  omega
