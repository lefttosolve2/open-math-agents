-- Credit: @Qwer2077
import OMAReductions.R_oeis_a174056_R1_H1_R1

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModAux fuel a (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * a) % m

private lemma powModAux_eq : ∀ (fuel a e m : ℕ), e < 2 ^ fuel →
    powModAux fuel a e m = (a ^ e) % m
  | 0, a, e, m, hlt => by
    have he : e = 0 := by simp at hlt; omega
    subst he; simp [powModAux]
  | fuel + 1, a, e, m, hlt => by
    unfold powModAux
    split_ifs with h0 hev
    · subst h0; simp
    · have hhalf : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      rw [powModAux_eq fuel a (e / 2) m hhalf]
      have he : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [he, pow_add]
      rw [Nat.mul_mod]
    · have hhalf : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      rw [powModAux_eq fuel a (e / 2) m hhalf]
      have he : e = (e / 2 + e / 2) + 1 := by omega
      conv_rhs => rw [he, pow_succ, pow_add]
      rw [Nat.mul_mod, Nat.mul_mod (a ^ (e / 2) * a ^ (e / 2)) a m,
          Nat.mul_mod (a ^ (e / 2)) (a ^ (e / 2)) m, Nat.mod_mod]

private def powMod (a e m : ℕ) : ℕ := powModAux 16 a e m

private lemma powMod_eq {a e m : ℕ} (he : e < 65536) : powMod a e m = (a ^ e) % m :=
  powModAux_eq 16 a e m (by omega)

private def sqIter : ℕ → ℕ → ℕ → ℕ
  | 0, x, m => x % m
  | k + 1, x, m => sqIter k ((x * x) % m) m

private lemma sqIter_eq : ∀ (e x m : ℕ), sqIter e x m = x ^ (2 ^ e) % m
  | 0, x, m => by simp [sqIter]
  | k + 1, x, m => by
    rw [sqIter, sqIter_eq k ((x * x) % m) m, ← Nat.pow_mod, ← sq, ← pow_mul, ← pow_succ']

private lemma fermat_three {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : 3 ^ (p - 1) % p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0
    have := Nat.le_of_dvd (by decide) hd
    omega
  have hf : (3 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hne
  have hm : 3 ^ (p - 1) % p = 1 % p := by
    rw [← ZMod.natCast_eq_natCast_iff']
    push_cast
    exact hf
  rwa [Nat.mod_eq_of_lt (by omega : 1 < p)] at hm

private lemma not_prime_of_dvd_lt {n d : ℕ} (hd1 : 1 < d) (hdn : d < n) (hdvd : d ∣ n) :
    ¬ n.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega

private def isPrimeB (m : ℕ) : Bool :=
  decide (2 ≤ m) &&
    (List.range 59).all (fun d => decide (d < 2) || decide (d = m) || decide (m % d ≠ 0))

private lemma isPrimeB_of_prime {m : ℕ} (hm : m.Prime) : isPrimeB m = true := by
  unfold isPrimeB
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hm.two_le, fun d _ => ?_⟩
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  by_cases hd2 : d < 2
  · exact Or.inl (Or.inl hd2)
  · by_cases hdm : d = m
    · exact Or.inl (Or.inr hdm)
    · right
      intro hmod
      rcases hm.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl
      · omega
      · exact hdm rfl

private lemma oma_sub_one_dvd_pow_sub_one (x : ℕ) (hx : 1 ≤ x) : ∀ k : ℕ, x - 1 ∣ x ^ k - 1
  | 0 => by simp
  | k + 1 => by
    have ih := oma_sub_one_dvd_pow_sub_one x hx k
    have h1 : 1 ≤ x ^ k := Nat.one_le_pow k x (by omega)
    have hsplit : x ^ (k + 1) - 1 = (x - 1) * x ^ k + (x ^ k - 1) := by
      zify [hx, h1, show 1 ≤ x ^ (k + 1) from Nat.one_le_pow (k + 1) x (by omega)]
      ring
    rw [hsplit]
    exact dvd_add (dvd_mul_right _ _) ih

private lemma prime_of_mersenne_prime {e : ℕ} (hm : (mersenne e).Prime) : e.Prime := by
  have he2 : 2 ≤ e := by
    by_contra hlt
    have : e = 0 ∨ e = 1 := by omega
    rcases this with rfl | rfl
    · exact absurd hm (by decide)
    · exact absurd hm (by decide)
  refine ⟨by rw [Nat.isUnit_iff]; omega, fun a b hab => ?_⟩
  by_cases ha1 : a = 1
  · left; simp [ha1]
  · right
    have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hab; omega
    have hme : mersenne e = 2 ^ e - 1 := rfl
    have hd : 2 ^ a - 1 ∣ mersenne e := by
      rw [hme, hab, pow_mul]
      exact oma_sub_one_dvd_pow_sub_one (2 ^ a) Nat.one_le_two_pow b
    rcases hm.eq_one_or_self_of_dvd (2 ^ a - 1) hd with h1 | h2
    · have : 4 ≤ 2 ^ a := by
        calc 4 = 2 ^ 2 := rfl
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · have hae : 2 ^ a = 2 ^ e := by
        have hpa : 1 ≤ 2 ^ a := Nat.one_le_two_pow
        have hpe : 1 ≤ 2 ^ e := Nat.one_le_two_pow
        rw [hme] at h2; omega
      have : a = e := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h <;>
          (have := Nat.pow_lt_pow_right (by omega : 1 < 2) h; omega)
      have hb1 : b = 1 := by nlinarith
      simp [hb1]

private def checkCert (e tag d : ℕ) : Bool :=
  match tag with
  | 0 => decide (1 < d) && decide (d < 2 ^ ((if e ≤ 30 then e else 30)) + 5) && decide ((powMod 2 e d + 5) % d = 0)
  | 1 => decide (1 < d) && decide (d < 2 ^ ((if e ≤ 30 then e else 30)) - 1) && decide (powMod 2 e d = 1)
  | _ =>
    let M := 2 ^ e - 1
    decide (9 < M) && decide (sqIter e 3 M ≠ 9)

private lemma checkCert_sound {e tag d : ℕ} (_he : 11 ≤ e) (he_lt : e < 65536)
    (hc : checkCert e tag d = true) :
    ¬ ((mersenne e).Prime ∧ (2 ^ e + 5).Prime) := by
  rintro ⟨hm, h5⟩
  have hmin : 2 ^ (if e ≤ 30 then e else 30) ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) ((by split_ifs <;> omega))
  unfold checkCert at hc
  match tag with
  | 0 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨hd1, hdlt⟩, hmod⟩
    rw [powMod_eq he_lt, Nat.mod_add_mod] at hmod
    exact not_prime_of_dvd_lt hd1 (by omega) (Nat.dvd_of_mod_eq_zero hmod) h5
  | 1 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨hd1, hdlt⟩, hmod⟩
    rw [powMod_eq he_lt] at hmod
    have hpos : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    have hdm : d * (2 ^ e / d) + 2 ^ e % d = 2 ^ e := Nat.div_add_mod (2 ^ e) d
    rw [hmod] at hdm
    have hdvd : d ∣ 2 ^ e - 1 := ⟨2 ^ e / d, by omega⟩
    exact not_prime_of_dvd_lt hd1 (by omega) hdvd hm
  | _ + 2 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨hM9, hsq⟩
    rw [sqIter_eq] at hsq
    have hme : mersenne e = 2 ^ e - 1 := rfl
    rw [hme] at hm
    have hf := fermat_three hm (by omega)
    have hsplit : 2 ^ e = (2 ^ e - 1 - 1) + 2 := by omega
    have hpow_eq : 3 ^ (2 ^ e) = 3 ^ (2 ^ e - 1 - 1) * 3 ^ 2 := by
      rw [← pow_add, ← hsplit]
    have heq : 3 ^ (2 ^ e) % (2 ^ e - 1) = 9 := by
      rw [hpow_eq, Nat.mul_mod, hf, one_mul, Nat.mod_mod]
      exact Nat.mod_eq_of_lt hM9
    exact hsq heq

private def certsRev : List (ℕ × ℕ × ℕ) :=
  [(3299, 0, 11), (3257, 0, 41), (3251, 0, 23), (3221, 0, 173), (3209, 0, 11), (3203, 2, 0), (3191, 0, 103), (3167, 0, 59), (3137, 0, 37), (3119, 0, 11), (3089, 0, 11), (3083, 0, 251), (3041, 1, 24329), (3023, 0, 96931), (3011, 0, 3041), (2999, 0, 11), (2969, 0, 11), (2963, 1, 5927), (2957, 0, 37), (2939, 0, 11), (2927, 2, 0), (2909, 0, 11), (2903, 1, 5807), (2897, 0, 41), (2879, 0, 11), (2861, 0, 47), (2843, 0, 863), (2837, 0, 41), (2819, 0, 11), (2801, 2, 0), (2789, 0, 11), (2777, 0, 37), (2753, 1, 4795727), (2741, 0, 37), (2729, 0, 11), (2711, 0, 131), (2699, 0, 11), (2693, 2, 0), (2687, 1, 198839), (2663, 1, 63913), (2657, 0, 23), (2633, 0, 37), (2621, 0, 53), (2609, 0, 11), (2591, 0, 23), (2579, 0, 11), (2549, 0, 11), (2543, 0, 809), (2531, 1, 789673), (2477, 0, 41), (2459, 0, 11), (2447, 0, 47), (2441, 2, 0), (2423, 0, 1699), (2417, 0, 37), (2411, 1, 19289), (2399, 0, 11), (2393, 0, 23), (2381, 0, 37), (2357, 0, 41), (2351, 0, 167), (2339, 0, 11), (2333, 0, 251), (2309, 0, 11), (2297, 0, 41), (2273, 0, 37), (2267, 2, 0), (2243, 2, 0), (2237, 0, 37), (2213, 0, 2423), (2207, 1, 123593), (2153, 0, 53), (2141, 1, 389663), (2129, 0, 11), (2111, 1, 341983), (2099, 0, 11), (2087, 0, 139), (2081, 1, 266369), (2069, 0, 11), (2063, 0, 23), (2039, 0, 11), (2027, 0, 1213), (2003, 0, 1373), (1997, 0, 23), (1979, 0, 11), (1973, 0, 3023), (1949, 0, 11), (1931, 0, 23), (1913, 0, 37), (1907, 2, 0), (1901, 0, 1597), (1889, 0, 11), (1877, 0, 37), (1871, 0, 2161), (1847, 0, 22343), (1823, 1, 120319), (1811, 0, 139), (1787, 2, 0), (1733, 0, 23), (1721, 0, 641), (1709, 0, 11), (1697, 0, 37), (1667, 0, 23), (1637, 0, 41), (1619, 0, 11), (1613, 2, 0), (1607, 0, 19583), (1601, 0, 23), (1583, 0, 251), (1571, 2, 0), (1559, 0, 11), (1553, 0, 37), (1523, 1, 2522089), (1511, 1, 3023), (1499, 0, 11), (1493, 2, 0), (1487, 0, 293), (1481, 0, 37), (1451, 0, 3677), (1439, 0, 11), (1433, 0, 251), (1427, 0, 59), (1409, 0, 11), (1373, 0, 37), (1367, 1, 10937), (1361, 0, 17317), (1319, 0, 11), (1307, 0, 89849), (1301, 0, 37), (1289, 0, 11), (1283, 0, 251), (1277, 0, 41), (1259, 0, 11), (1229, 0, 11), (1223, 0, 967), (1217, 0, 41), (1193, 0, 37), (1187, 1, 256393), (1181, 0, 2663), (1163, 2, 0), (1151, 0, 103), (1109, 0, 11), (1103, 0, 5557), (1097, 0, 41), (1091, 1, 87281), (1061, 0, 53), (1049, 0, 11), (1031, 0, 1889), (1019, 0, 11), (1013, 0, 37), (983, 0, 139), (977, 0, 37), (971, 0, 197), (953, 0, 641), (947, 0, 103), (941, 0, 23), (929, 0, 11), (911, 0, 15773), (887, 1, 16173559), (881, 1, 26431), (863, 1, 8258911), (857, 0, 41), (839, 0, 11), (827, 0, 63241), (821, 2, 0), (809, 0, 11), (797, 0, 37), (773, 0, 1423), (761, 0, 37), (743, 0, 23), (719, 0, 11), (701, 1, 796337), (683, 0, 251), (677, 0, 23), (659, 0, 11), (653, 0, 37), (647, 0, 50287), (641, 0, 103), (617, 0, 37), (599, 0, 11), (593, 0, 53), (587, 1, 554129), (569, 0, 11), (563, 2, 0), (557, 0, 41), (521, 0, 3929), (509, 0, 11), (503, 2, 0), (491, 0, 17891), (479, 0, 11), (467, 0, 7237), (461, 0, 503), (449, 0, 11), (443, 0, 11161), (431, 0, 139), (419, 0, 11), (401, 0, 37), (389, 0, 11), (383, 0, 59), (359, 0, 11), (353, 0, 1459), (347, 0, 23), (317, 0, 41), (311, 1, 5344847), (293, 0, 37), (281, 0, 23), (269, 0, 11), (263, 1, 23671), (257, 0, 37), (251, 0, 557), (239, 0, 11), (233, 0, 103), (227, 0, 179), (197, 0, 41), (191, 1, 383), (179, 0, 11), (173, 1, 730753), (167, 0, 61613), (149, 0, 11), (137, 0, 41), (131, 0, 103), (113, 0, 37), (107, 0, 95569), (101, 0, 47), (89, 0, 11), (83, 0, 23), (71, 0, 34961), (59, 0, 11), (53, 1, 6361), (47, 1, 2351), (41, 0, 37), (29, 0, 11), (23, 0, 1277), (17, 0, 23), (11, 1, 23)]

private def checkCover : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | 0, _ => true
  | j + 1, cs =>
    let e := 6 * j + 11
    if isPrimeB e then
      match cs with
      | [] => false
      | (ce, tag, d) :: rest => decide (ce = e) && checkCert e tag d && checkCover j rest
    else checkCover j cs

private lemma checkCover_sound : ∀ (k : ℕ) (cs : List (ℕ × ℕ × ℕ)),
    k ≤ 552 → checkCover k cs = true →
    ∀ j, j < k → (6 * j + 11).Prime →
      ¬ ((mersenne (6 * j + 11)).Prime ∧ (2 ^ (6 * j + 11) + 5).Prime)
  | 0, _, _, _, _, hj, _ => by omega
  | k + 1, cs, hk, hc, j, hj, hp => by
    unfold checkCover at hc
    dsimp only at hc
    by_cases hjk : j = k
    · subst hjk
      have hpb : isPrimeB (6 * j + 11) = true := isPrimeB_of_prime hp
      rw [if_pos hpb] at hc
      cases cs with
      | nil => simp at hc
      | cons c rest =>
        rcases c with ⟨ce, tag, d⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        rcases hc with ⟨⟨rfl, hcc⟩, _⟩
        exact checkCert_sound (by omega) (by omega) hcc
    · split_ifs at hc with hpb
      · cases cs with
        | nil => simp at hc
        | cons c rest =>
          rcases c with ⟨ce, tag, d⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact checkCover_sound k rest (by omega) hc.2 j (by omega) hp
      · exact checkCover_sound k cs (by omega) hc j (by omega) hp

set_option maxRecDepth 20000 in
private lemma all_certs_ok : checkCover 552 certsRev = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a174056_R1_H1_R1.H1 := by
  intro e he hm hmod h5
  rcases hmod with rfl | hm5
  · left; decide
  · by_cases he5 : e = 5
    · subst he5; right; decide
    · exfalso
      have hep : e.Prime := prime_of_mersenne_prime hm
      have hge11 : 11 ≤ e := by omega
      let j := (e - 11) / 6
      have hej : e = 6 * j + 11 := by omega
      rw [hej] at hep hm h5
      exact checkCover_sound 552 certsRev (le_refl 552) all_certs_ok j (by omega) hep ⟨hm, h5⟩
