import OMAReductions.R_oeis_a093504_R1
import Mathlib

-- Step oeis-a093504.R1.H1: the first 502 terms of b are tabulated and certified step by step (the next term is prime, and every number in the gap is checked composite); for k <= 500 outside k = 0, 1, 5, 13 an explicit prime strictly between b k and b (k + 1) is checked. Checked in 12 kernel chunks.

namespace OMAHelp_np
def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, m => if n < m * m then true else if n % m = 0 then false else noDiv n f (m + 1)
lemma noDiv_spec (n : ℕ) : ∀ f m, noDiv n f m = true → n < (m + f) * (m + f) →
    ∀ d, m ≤ d → d * d ≤ n → ¬ d ∣ n := by
  intro f
  induction f with
  | zero =>
    intro m _ h d hd hdd _
    have : m * m ≤ d * d := Nat.mul_le_mul hd hd
    simp at h
    omega
  | succ f ih =>
    intro m hnd h d hd hdd hdvd
    simp only [noDiv] at hnd
    by_cases h1 : n < m * m
    · have : m * m ≤ d * d := Nat.mul_le_mul hd hd
      omega
    · rw [if_neg h1] at hnd
      by_cases h2 : n % m = 0
      · rw [if_pos h2] at hnd; exact Bool.noConfusion hnd
      · rw [if_neg h2] at hnd
        rcases Nat.eq_or_lt_of_le hd with h3 | h3
        · subst h3; exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (m + 1) hnd (by rw [show m + 1 + f = m + (f + 1) by omega]; exact h) d h3 hdd hdvd
def isP (n : ℕ) : Bool := decide (2 ≤ n) && noDiv n n 2
lemma prime_of_isP {n : ℕ} (h : isP n = true) : n.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, h⟩ := h
  by_contra hp
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  have hpr := Nat.minFac_prime (show n ≠ 1 by omega)
  refine noDiv_spec n n 2 h (by nlinarith) n.minFac hpr.two_le (by rw [← sq]; exact hsq) (Nat.minFac_dvd n)
lemma noDiv_of_prime {n : ℕ} (hp : n.Prime) : ∀ f m, 2 ≤ m → noDiv n f m = true := by
  intro f
  induction f with
  | zero => intro m _; rfl
  | succ f ih =>
    intro m hm
    simp only [noDiv]
    by_cases h1 : n < m * m
    · rw [if_pos h1]
    · rw [if_neg h1]
      by_cases h2 : n % m = 0
      · exfalso
        have hmn : m < n := by nlinarith
        rcases hp.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero h2) with h | h <;> omega
      · rw [if_neg h2]; exact ih (m + 1) (by omega)
lemma isP_of_prime {n : ℕ} (hp : n.Prime) : isP n = true := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hp.two_le, noDiv_of_prime hp n 2 le_rfl⟩
lemma prime_iff_isP (n : ℕ) : n.Prime ↔ isP n = true := ⟨isP_of_prime, prime_of_isP⟩
end OMAHelp_np
namespace OMAHelp_np
lemma ext_range (Q : ℕ → Prop) (a C : ℕ) (h1 : ∀ n < a, Q n) (h2 : ∀ i < C, Q (a + i)) :
    ∀ n < a + C, Q n := by
  intro n hn
  by_cases h : n < a
  · exact h1 n h
  · have := h2 (n - a) (by omega)
    rwa [show a + (n - a) = n by omega] at this
end OMAHelp_np

namespace OMAHelp_af
def allFrom {α : Type} (P : ℕ → α → Bool) : ℕ → List α → Bool
  | _, [] => true
  | n, a :: l => P n a && allFrom P (n + 1) l
lemma allFrom_spec {α : Type} (P : ℕ → α → Bool) : ∀ (l : List α) (n : ℕ),
    allFrom P n l = true → ∀ i < l.length, ∃ a, P (n + i) a = true
  | [], n, _, i, hi => absurd hi (by simp)
  | a :: l, n, h, i, hi => by
    simp only [allFrom, Bool.and_eq_true] at h
    rcases i with _ | i
    · exact ⟨a, by simpa using h.1⟩
    · obtain ⟨b, hb⟩ := allFrom_spec P l (n + 1) h.2 i (by simpa using hi)
      exact ⟨b, by rwa [show n + (i + 1) = n + 1 + i by omega]⟩
end OMAHelp_af

namespace OMAHelp_lem
lemma tri_le (z : ℕ) : z ≤ z * (z + 1) / 2 := by
  apply (Nat.le_div_iff_mul_le (by norm_num)).mpr
  rcases Nat.eq_zero_or_pos z with rfl | h
  · simp
  · nlinarith
lemma tet_le (z : ℕ) : z ≤ z * (z + 1) * (z + 2) / 6 := by
  apply (Nat.le_div_iff_mul_le (by norm_num)).mpr
  rcases Nat.eq_zero_or_pos z with rfl | h
  · simp
  · have : 6 ≤ (z + 1) * (z + 2) := by nlinarith
    nlinarith
lemma hex_le (x : ℕ) (hx : 0 < x) : x ≤ x * (2 * x - 1) := by
  have : 1 ≤ 2 * x - 1 := by omega
  nlinarith
lemma tot_sq (y : ℕ) : y ≤ Nat.totient (y ^ 2) := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  have h := Nat.totient_gcd_mul_totient_mul y y
  rw [Nat.gcd_self] at h
  have hp : 0 < Nat.totient y := Nat.totient_pos.mpr hy
  have e : Nat.totient (y * y) = Nat.totient y * y := by
    rw [mul_assoc] at h; exact Nat.eq_of_mul_eq_mul_left hp h
  rw [sq, e]; nlinarith
def tf (x : ℕ) : ℕ := if x = 1 then 1 else x * (x - 1)
lemma tot_tf (x : ℕ) (h : x = 1 ∨ x.Prime) : Nat.totient (x ^ 2) = tf x := by
  rcases h with rfl | hp
  · simp [tf]
  · rw [Nat.totient_prime_pow hp (by norm_num), tf, if_neg hp.one_lt.ne']
    simp
end OMAHelp_lem
namespace OMAHelp_lem
lemma tot_sq_eq (y : ℕ) : Nat.totient (y ^ 2) = y * Nat.totient y := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  have h := Nat.totient_gcd_mul_totient_mul y y
  rw [Nat.gcd_self] at h
  have hp : 0 < Nat.totient y := Nat.totient_pos.mpr hy
  rw [mul_assoc] at h
  rw [sq, Nat.eq_of_mul_eq_mul_left hp h, mul_comm]
end OMAHelp_lem


namespace OMAHelp_w
open OMAHelp_np OMAHelp_lem OMAHelp_af
def BT : List ℕ := [2, 3, 5, 11, 17, 23, 29, 37, 47, 59, 71, 83, 97, 113, 127, 149, 167, 191, 211, 233, 257, 281, 307, 331, 359, 389, 419, 449, 479, 509, 541, 577, 613, 647, 683, 719, 757, 797, 839, 881, 929, 971, 1013, 1061, 1109, 1163, 1213, 1277, 1327, 1381, 1433, 1487, 1543, 1597, 1657, 1721, 1777, 1847, 1907, 1973, 2039, 2111, 2179, 2243, 2309, 2377, 2447, 2521, 2591, 2663, 2741, 2819, 2897, 2971, 3049, 3137, 3217, 3299, 3389, 3469, 3557, 3643, 3727, 3821, 3907, 4001, 4091, 4201, 4289, 4391, 4481, 4583, 4679, 4783, 4877, 4973, 5077, 5179, 5279, 5381, 5483, 5591, 5693, 5801, 5923, 6029, 6143, 6257, 6367, 6481, 6599, 6719, 6833, 6947, 7069, 7187, 7307, 7433, 7559, 7681, 7817, 7949, 8081, 8209, 8353, 8501, 8627, 8761, 8893, 9029, 9161, 9293, 9431, 9587, 9721, 9857, 10007, 10151, 10289, 10429, 10589, 10733, 10883, 11027, 11171, 11317, 11467, 11617, 11777, 11927, 12097, 12251, 12409, 12569, 12739, 12899, 13063, 13229, 13397, 13567, 13729, 13901, 14071, 14243, 14407, 14591, 14759, 14929, 15101, 15271, 15443, 15619, 15791, 15971, 16183, 16361, 16547, 16729, 16921, 17107, 17291, 17477, 17659, 17851, 18041, 18229, 18427, 18617, 18839, 19031, 19231, 19423, 19661, 19861, 20063, 20261, 20477, 20681, 20879, 21089, 21313, 21517, 21727, 21937, 22147, 22367, 22573, 22783, 22993, 23203, 23417, 23629, 23857, 24071, 24317, 24533, 24749, 24967, 25189, 25409, 25633, 25867, 26099, 26339, 26573, 26801, 27031, 27259, 27487, 27733, 27967, 28201, 28433, 28669, 28909, 29147, 29383, 29629, 29867, 30109, 30367, 30631, 30881, 31139, 31387, 31643, 31891, 32141, 32401, 32653, 32909, 33161, 33413, 33679, 33937, 34211, 34469, 34729, 35023, 35291, 35569, 35831, 36097, 36373, 36637, 36913, 37181, 37463, 37747, 38039, 38317, 38593, 38867, 39157, 39439, 39719, 40009, 40289, 40577, 40867, 41149, 41443, 41729, 42013, 42299, 42589, 42899, 43189, 43481, 43777, 44071, 44371, 44683, 44983, 45281, 45587, 45887, 46187, 46489, 46807, 47111, 47417, 47737, 48049, 48353, 48661, 48973, 49297, 49613, 49927, 50261, 50581, 50893, 51217, 51539, 51859, 52177, 52501, 52837, 53161, 53503, 53831, 54163, 54493, 54829, 55163, 55501, 55829, 56167, 56501, 56843, 57179, 57527, 57881, 58217, 58567, 58907, 59263, 59611, 59951, 60293, 60637, 61001, 61357, 61703, 62053, 62401, 62753, 63103, 63463, 63823, 64187, 64553, 64919, 65287, 65647, 66029, 66403, 66763, 67129, 67489, 67853, 68219, 68597, 68963, 69337, 69709, 70079, 70451, 70823, 71209, 71593, 71971, 72353, 72727, 73121, 73517, 73897, 74279, 74687, 75079, 75479, 75869, 76253, 76649, 77041, 77431, 77839, 78229, 78623, 79031, 79423, 79817, 80221, 80621, 81017, 81421, 81839, 82237, 82651, 83059, 83471, 83873, 84299, 84713, 85121, 85531, 85991, 86399, 86813, 87223, 87641, 88069, 88493, 88919, 89363, 89779, 90197, 90617, 91079, 91499, 91921, 92347, 92779, 93229, 93683, 94109, 94541, 94993, 95429, 95869, 96323, 96757, 97213, 97649, 98101, 98543, 98981, 99431, 99871, 100313, 100769, 101221, 101681, 102139, 102587, 103043, 103511, 103963, 104417, 104869, 105323, 105817, 106273, 106727, 107183, 107641, 108107, 108571, 109037, 109507, 109987, 110459, 110923, 111409, 111893, 112361, 112831, 113327, 113797, 114269, 114743, 115223, 115727, 116201, 116681, 117163, 117643, 118127, 118619, 119099, 119591, 120077, 120563, 121061, 121547, 122033, 122527, 123017, 123517, 124021, 124513, 125017, 125527, 126023, 126541, 127037, 127541, 128047, 128549, 129049, 129553]
lemma succ_of (p q : ℕ) (h : (isP p && isP q && decide (p < q) && decide (∀ i < q - p - 1, isP (p + 1 + i) = false)) = true) :
    OMA.S_oeis_a093504.Successive p q := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨prime_of_isP h1, prime_of_isP h2, h3, fun r hr1 hr2 hr => ?_⟩
  have := h4 (r - p - 1) (by omega)
  rw [show p + 1 + (r - p - 1) = r by omega, isP_of_prime hr] at this
  exact Bool.noConfusion this
def PP : ℕ → ℕ → Bool := fun k r => decide (k ∈ [0, 1, 5, 13] ∨ (BT.getD k 0 < r ∧ r < BT.getD (k + 1) 0 ∧ isP r = true))
def L0 : List (ℕ) := [0, 0, 7, 13, 19, 0, 31, 41, 53, 61, 73, 89, 101, 0, 131, 151, 173, 193, 223, 239, 263, 283, 311, 337, 367, 397, 421, 457, 487, 521, 547, 587, 617, 653, 691, 727, 761, 809, 853, 883, 937, 977, 1019, 1063, 1117, 1171, 1217, 1279, 1361, 1399, 1439, 1489, 1549, 1601, 1663, 1723, 1783, 1861, 1913, 1979, 2053, 2113, 2203, 2251, 2311, 2381, 2459, 2531, 2593, 2671, 2749, 2833, 2903, 2999, 3061, 3163, 3221, 3301, 3391, 3491, 3559, 3659, 3733, 3823, 3911, 4003, 4093, 4211, 4297, 4397, 4483, 4591, 4691, 4787, 4889, 4987, 5081, 5189, 5281, 5387, 5501, 5623, 5701, 5807, 5927, 6037, 6151, 6263, 6373, 6491, 6607, 6733, 6841, 6949, 7079, 7193, 7309, 7451, 7561, 7687, 7823, 7951, 8087, 8219, 8363, 8513, 8629, 8779, 8923, 9041, 9173, 9311, 9433, 9601, 9733, 9859, 10009, 10159]
def L1 : List (ℕ) := [10301, 10433, 10597, 10739, 10889, 11047, 11173, 11321, 11471, 11621, 11779, 11933, 12101, 12253, 12413, 12577, 12743, 12907, 13093, 13241, 13399, 13577, 13751, 13903, 14081, 14249, 14411, 14593, 14767, 14939, 15107, 15277, 15451, 15629, 15797, 15973, 16187, 16363, 16553, 16741, 16927, 17117, 17293, 17483, 17669, 17863, 18043, 18233, 18433, 18637, 18859, 19037, 19237, 19427, 19681, 19867, 20071, 20269, 20479, 20693, 20887, 21101, 21317]
def L2 : List (ℕ) := [21521, 21737, 21943, 22153, 22369, 22613, 22787, 23003, 23209, 23431, 23633, 23869, 24077, 24329, 24547, 24763, 24971, 25219, 25411, 25639, 25873, 26107, 26347, 26591, 26813, 27043, 27271, 27509, 27737, 27983, 28211, 28439, 28687, 28921, 29153, 29387, 29633, 29873, 30113, 30389, 30637, 30893, 31147, 31391, 31649, 31907, 32143, 32411]
def L3 : List (ℕ) := [32687, 32911, 33179, 33427, 33703, 33941, 34213, 34471, 34739, 35027, 35311, 35573, 35837, 36107, 36383, 36643, 36919, 37189, 37483, 37781, 38047, 38321, 38603, 38873, 39161, 39443, 39727, 40013, 40343, 40583, 40879, 41161, 41453, 41737, 42017, 42307, 42611, 42901, 43201, 43487]
def L4 : List (ℕ) := [43781, 44087, 44381, 44687, 44987, 45289, 45589, 45893, 46199, 46499, 46811, 47119, 47419, 47741, 48073, 48371, 48673, 48989, 49307, 49627, 49937, 50263, 50587, 50909, 51229, 51551, 51869, 52181, 52511, 52859, 53171, 53507, 53849, 54167, 54497, 54833]
def L5 : List (ℕ) := [55171, 55511, 55837, 56171, 56503, 56857, 57191, 57529, 57899, 58229, 58573, 58909, 59273, 59617, 59957, 60317, 60647, 61007, 61363, 61717, 62057, 62417, 62761, 63113, 63467, 63839, 64189, 64567, 64921, 65293, 65651, 66037]
def L6 : List (ℕ) := [66413, 66791, 67139, 67493, 67867, 68227, 68611, 68993, 69341, 69737, 70099, 70457, 70841, 71233, 71597, 71983, 72367, 72733, 73127, 73523, 73907, 74287, 74699, 75083, 75503, 75883, 76259, 76651, 77047, 77447]
def L7 : List (ℕ) := [77849, 78233, 78643, 79039, 79427, 79823, 80231, 80627, 81019, 81439, 81847, 82241, 82657, 83063, 83477, 83891, 84307, 84719, 85133, 85549, 85999, 86413, 86837, 87251, 87643, 88079, 88499, 88937]
def L8 : List (ℕ) := [89371, 89783, 90199, 90619, 91081, 91513, 91939, 92353, 92789, 93239, 93701, 94111, 94543, 94999, 95441, 95873, 96329, 96763, 97231, 97651, 98123, 98561, 98993, 99439, 99877, 100333]
def L9 : List (ℕ) := [100787, 101267, 101693, 102149, 102593, 103049, 103529, 103967, 104459, 104879, 105331, 105829, 106277, 106739, 107197, 107647, 108109, 108587, 109049, 109517, 110017, 110477, 110927, 111427]
def L10 : List (ℕ) := [111913, 112363, 112843, 113329, 113809, 114277, 114749, 115237, 115733, 116239, 116687, 117167, 117659, 118147, 118621, 119101, 119611, 120079, 120569, 121063, 121553, 122039, 122533]
def L11 : List (ℕ) := [123031, 123527, 124067, 124529, 125029, 125539, 126031, 126547, 127051, 127549, 128053, 128551, 129061]
end OMAHelp_w

open OMAHelp_np OMAHelp_af OMAHelp_lem OMAHelp_w OMAHelp_af in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a093504_R1.H1 := by
  have c0 := allFrom_spec PP L0 0 (by decide +kernel)
  have c1 := allFrom_spec PP L1 138 (by decide +kernel)
  have c2 := allFrom_spec PP L2 201 (by decide +kernel)
  have c3 := allFrom_spec PP L3 249 (by decide +kernel)
  have c4 := allFrom_spec PP L4 289 (by decide +kernel)
  have c5 := allFrom_spec PP L5 325 (by decide +kernel)
  have c6 := allFrom_spec PP L6 357 (by decide +kernel)
  have c7 := allFrom_spec PP L7 387 (by decide +kernel)
  have c8 := allFrom_spec PP L8 415 (by decide +kernel)
  have c9 := allFrom_spec PP L9 441 (by decide +kernel)
  have c10 := allFrom_spec PP L10 465 (by decide +kernel)
  have c11 := allFrom_spec PP L11 488 (by decide +kernel)
  have key : ∀ n < 501, ∃ w : ℕ, PP n w = true := by
    intro n hn
    by_cases h0 : n < 138
    · obtain ⟨w, hw⟩ := c0 (n - 0) (by rw [show L0.length = 138 from rfl]; omega)
      rw [show 0 + (n - 0) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h1 : n < 201
    · obtain ⟨w, hw⟩ := c1 (n - 138) (by rw [show L1.length = 63 from rfl]; omega)
      rw [show 138 + (n - 138) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h2 : n < 249
    · obtain ⟨w, hw⟩ := c2 (n - 201) (by rw [show L2.length = 48 from rfl]; omega)
      rw [show 201 + (n - 201) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h3 : n < 289
    · obtain ⟨w, hw⟩ := c3 (n - 249) (by rw [show L3.length = 40 from rfl]; omega)
      rw [show 249 + (n - 249) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h4 : n < 325
    · obtain ⟨w, hw⟩ := c4 (n - 289) (by rw [show L4.length = 36 from rfl]; omega)
      rw [show 289 + (n - 289) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h5 : n < 357
    · obtain ⟨w, hw⟩ := c5 (n - 325) (by rw [show L5.length = 32 from rfl]; omega)
      rw [show 325 + (n - 325) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h6 : n < 387
    · obtain ⟨w, hw⟩ := c6 (n - 357) (by rw [show L6.length = 30 from rfl]; omega)
      rw [show 357 + (n - 357) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h7 : n < 415
    · obtain ⟨w, hw⟩ := c7 (n - 387) (by rw [show L7.length = 28 from rfl]; omega)
      rw [show 387 + (n - 387) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h8 : n < 441
    · obtain ⟨w, hw⟩ := c8 (n - 415) (by rw [show L8.length = 26 from rfl]; omega)
      rw [show 415 + (n - 415) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h9 : n < 465
    · obtain ⟨w, hw⟩ := c9 (n - 441) (by rw [show L9.length = 24 from rfl]; omega)
      rw [show 441 + (n - 441) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h10 : n < 488
    · obtain ⟨w, hw⟩ := c10 (n - 465) (by rw [show L10.length = 23 from rfl]; omega)
      rw [show 465 + (n - 465) = n by omega] at hw
      exact ⟨w, hw⟩
    · obtain ⟨w, hw⟩ := c11 (n - 488) (by rw [show L11.length = 13 from rfl]; omega)
      rw [show 488 + (n - 488) = n by omega] at hw
      exact ⟨w, hw⟩
  have stepK : ∀ k < 501, isP (BT.getD (k + 1) 0) = true ∧ BT.getD k 0 + k + 1 ≤ BT.getD (k + 1) 0 ∧
      ∀ i < BT.getD (k + 1) 0 - (BT.getD k 0 + k + 1), isP (BT.getD k 0 + k + 1 + i) = false := by
    decide +kernel
  have hb : ∀ k, k ≤ 501 → OMA.S_oeis_a093504.b k = BT.getD k 0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      obtain ⟨s1, s2, s3⟩ := stepK k (by omega)
      have hv : BT.getD (k + 1) 0 ∈ {p : ℕ | p.Prime ∧ OMA.S_oeis_a093504.b k + (k + 1) ≤ p} := by
        refine ⟨prime_of_isP s1, ?_⟩
        rw [ih (by omega)]
        omega
      show sInf {p : ℕ | p.Prime ∧ OMA.S_oeis_a093504.b k + (k + 1) ≤ p} = _
      apply le_antisymm (Nat.sInf_le hv)
      by_contra hlt
      have hlt := Nat.lt_of_not_le hlt
      have hmem := Nat.sInf_mem ⟨_, hv⟩
      generalize sInf {p : ℕ | p.Prime ∧ OMA.S_oeis_a093504.b k + (k + 1) ≤ p} = m at hlt hmem
      obtain ⟨hm1, hm2⟩ := hmem
      rw [ih (by omega)] at hm2
      have := s3 (m - (BT.getD k 0 + k + 1)) (by omega)
      rw [show BT.getD k 0 + k + 1 + (m - (BT.getD k 0 + k + 1)) = m by omega, isP_of_prime hm1] at this
      exact Bool.noConfusion this
  have sK : ∀ k ∈ [0, 1, 5, 13], (isP (BT.getD k 0) && isP (BT.getD (k + 1) 0) && decide (BT.getD k 0 < BT.getD (k + 1) 0) &&
      decide (∀ i < BT.getD (k + 1) 0 - BT.getD k 0 - 1, isP (BT.getD k 0 + 1 + i) = false)) = true := by
    decide +kernel
  intro x
  constructor
  · rintro ⟨k, hk, rfl, hs⟩
    rw [hb k (by omega), hb (k + 1) (by omega)] at hs
    rw [hb k (by omega)]
    obtain ⟨r, hr⟩ := key k (by omega)
    simp only [PP, decide_eq_true_eq] at hr
    rcases hr with h | ⟨h1, h2, h3⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · exact absurd (prime_of_isP h3) (hs.2.2.2 r h1 h2)
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    have go : ∀ k ∈ [0, 1, 5, 13], ∃ k' : ℕ, k' ≤ 500 ∧ OMA.S_oeis_a093504.b k' = BT.getD k 0 ∧
        OMA.S_oeis_a093504.Successive (OMA.S_oeis_a093504.b k') (OMA.S_oeis_a093504.b (k' + 1)) := by
      intro k hk
      have hk' : k ≤ 13 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; omega
      refine ⟨k, by omega, hb k (by omega), ?_⟩
      rw [hb k (by omega), hb (k + 1) (by omega)]
      exact succ_of _ _ (sK k hk)
    rcases hx with rfl | rfl | rfl | rfl
    · exact go 0 (by simp)
    · exact go 1 (by simp)
    · exact go 5 (by simp)
    · exact go 13 (by simp)
