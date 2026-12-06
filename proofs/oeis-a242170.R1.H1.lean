import OMAReductions.R_oeis_a242170_R1
import Mathlib

-- Step oeis-a242170.R1.H1: hypothesis H1 of reduction oeis-a242170.R1
-- Credit: @58trgrgy2s-oss
-- Witness table: for each 2 ≤ n ≤ 100 a prime p | T(n) with p ∤ T(k) for 0 < k < n, checked by kernel
-- evaluation of T(0..100); witnesses (up to 39 digits) certified by Bool Pratt certificates.

namespace OMA.P_oeis_a242170_R1_H1

open OMA.S_oeis_a242170

def pw (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => Nat.blt n (d * d) ||
      (!(Nat.beq (n % d) 0) && !(Nat.beq (n % (d + 2)) 0) && pw n f (d + 6))

theorem pw_sound (n : ℕ) : ∀ (f d : ℕ), d % 6 = 5 → pw n f d = true →
    ∀ e, d ≤ e → e * e ≤ n → (e % 6 = 1 ∨ e % 6 = 5) → n % e ≠ 0 := by
  intro f
  induction f with
  | zero => intro d _ h; simp [pw] at h
  | succ f ih =>
    intro d hd h e hde hen he6
    simp only [pw, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, Nat.beq_eq, ne_eq] at h
    rcases h with h | ⟨⟨h1, h2⟩, h3⟩
    · exfalso
      have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · have hc : e = d ∨ e = d + 2 ∨ d + 6 ≤ e := by omega
      rcases hc with rfl | rfl | hc
      · exact h1
      · exact h2
      · exact ih (d + 6) (by omega) h3 e hc hen he6

def pt (n : ℕ) : Bool :=
  Nat.ble 5 n && !(Nat.beq (n % 2) 0) && !(Nat.beq (n % 3) 0) && pw n 400 5

theorem pt_sound (n : ℕ) (h : pt n = true) : n.Prime := by
  simp only [pt, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', Bool.eq_false_iff, Nat.beq_eq,
    ne_eq] at h
  obtain ⟨⟨⟨h5, h2⟩, h3⟩, hw⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hmp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hdvd := Nat.minFac_dvd n
  have hm2 : n.minFac ≠ 2 := fun h => h2 (Nat.mod_eq_zero_of_dvd (h ▸ hdvd))
  have hm3 : n.minFac ≠ 3 := fun h => h3 (Nat.mod_eq_zero_of_dvd (h ▸ hdvd))
  have hm5 : 5 ≤ n.minFac := by
    have := hmp.two_le
    rcases (show n.minFac = 2 ∨ n.minFac = 3 ∨ n.minFac = 4 ∨ 5 ≤ n.minFac by omega) with
      h | h | h | h
    · exact absurd h hm2
    · exact absurd h hm3
    · exfalso; rw [h] at hmp; norm_num at hmp
    · exact h
  have h6 : n.minFac % 6 = 1 ∨ n.minFac % 6 = 5 := by
    have a2 : ¬ 2 ∣ n.minFac := fun hd =>
      hm2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hmp).mp hd).symm
    have a3 : ¬ 3 ∣ n.minFac := fun hd =>
      hm3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hmp).mp hd).symm
    omega
  exact pw_sound n 400 5 rfl hw n.minFac hm5 (by nlinarith) h6
    (Nat.mod_eq_zero_of_dvd hdvd)

/-- `powMod v f b e = b ^ e % v` when `e < 256 ^ f` (eight exponent bits per step). -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e => (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    unfold powMod
    rw [powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem zpow_one_iff (p a e : ℕ) (hp : 1 < p) :
    ((a : ZMod p) ^ e = 1) ↔ a ^ e % p = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]

/-- Lucas (Pratt) primality certificate; `E` lists the prime factorization of `p - 1` as
(prime, exponent) pairs. -/
theorem lucas_cert (p a f : ℕ) (E : List (ℕ × ℕ)) (hp : 1 < p) (hL : ∀ x ∈ E, x.1.Prime)
    (hfac : (E.map (fun x => x.1 ^ x.2)).prod = p - 1) (hf : p - 1 < 256 ^ f)
    (ha : powMod p f a (p - 1) = 1)
    (hd : ∀ x ∈ E, powMod p f a ((p - 1) / x.1) ≠ 1) : p.Prime := by
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [zpow_one_iff p a _ hp, ← powMod_eq p f a _ hf, ha]
  · intro q hq hdvd
    rw [← hfac] at hdvd
    obtain ⟨b, hb, hqb⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    have hqx : q = x.1 :=
      (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp (hq.dvd_of_dvd_pow hqb)
    subst hqx
    rw [ne_eq, zpow_one_iff p a _ hp, ← powMod_eq p f a _
      (lt_of_le_of_lt (Nat.div_le_self _ _) hf)]
    exact hd x hx

/-- One Pratt step: `p` with base `a` and factorization `E` of `p - 1`, whose primes pass `ok`. -/
def chkEntry (ok : ℕ → Bool) (p a : ℕ) (E : List (ℕ × ℕ)) : Bool :=
  let f := Nat.log2 p / 8 + 1
  Nat.blt 1 p && Nat.blt (p - 1) (256 ^ f) && Nat.beq (E.map (fun x => x.1 ^ x.2)).prod (p - 1) &&
    E.all (fun x => ok x.1) && Nat.beq (powMod p f a (p - 1)) 1 &&
    E.all (fun x => !(Nat.beq (powMod p f a ((p - 1) / x.1)) 1))

theorem prime_of_chkEntry (ok : ℕ → Bool) (hok : ∀ q, ok q = true → q.Prime) (p a : ℕ)
    (E : List (ℕ × ℕ)) (h : chkEntry ok p a E = true) : p.Prime := by
  simp only [chkEntry, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, List.all_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, hf⟩, hfac⟩, hL⟩, ha⟩, hd⟩ := h
  exact lucas_cert p a _ E h1 (fun x hx => hok _ (hL x hx)) hfac hf ha hd

/-- Check a list of Pratt entries in order; each may use small primes (`base`) or earlier entries. -/
def chkList (base : ℕ → Bool) : List (ℕ × ℕ × List (ℕ × ℕ)) → List ℕ → Bool
  | [], _ => true
  | (p, a, E) :: rest, acc =>
      chkEntry (fun q => base q || acc.contains q) p a E && chkList base rest (p :: acc)

theorem chkList_sound (base : ℕ → Bool) (hb : ∀ q, base q = true → q.Prime) :
    ∀ (L : List (ℕ × ℕ × List (ℕ × ℕ))) (acc : List ℕ), (∀ q ∈ acc, q.Prime) →
      chkList base L acc = true → ∀ x ∈ L, x.1.Prime := by
  intro L
  induction L with
  | nil => intro _ _ _ x hx; simp at hx
  | cons e rest ih =>
    obtain ⟨p, a, E⟩ := e
    intro acc hacc h x hx
    simp only [chkList, Bool.and_eq_true] at h
    have hp : p.Prime := prime_of_chkEntry _ (fun q hq => by
      simp only [Bool.or_eq_true, List.contains_iff_mem] at hq
      rcases hq with hq | hq
      · exact hb q hq
      · exact hacc q hq) p a E h.1
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hp
    · exact ih (p :: acc) (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hp
        · exact hacc q hq) h.2 x hx

def base (q : ℕ) : Bool := Nat.beq q 2 || Nat.beq q 3 || (Nat.blt q 1000000 && pt q)

theorem base_sound (q : ℕ) (h : base q = true) : q.Prime := by
  simp only [base, Bool.or_eq_true, Nat.beq_eq, Bool.and_eq_true] at h
  rcases h with (h | h) | h
  · subst h; exact Nat.prime_two
  · subst h; exact Nat.prime_three
  · exact pt_sound q h.2

def CERTS : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (42998951, 7, [(2, 1), (5, 2), (17, 1), (50587, 1)]),
  (41931041, 3, [(2, 5), (5, 1), (262069, 1)]),
  (1196267, 2, [(2, 1), (251, 1), (2383, 1)]),
  (52635749, 2, [(2, 2), (11, 1), (1196267, 1)]),
  (1296973, 7, [(2, 2), (3, 4), (4003, 1)]),
  (17626949, 2, [(2, 2), (37, 1), (119101, 1)]),
  (1304394227, 2, [(2, 1), (37, 1), (17626949, 1)]),
  (933978809, 3, [(2, 3), (7, 2), (61, 1), (139, 1), (281, 1)]),
  (2062225210273, 13, [(2, 5), (3, 1), (23, 1), (933978809, 1)]),
  (31551555041, 7, [(2, 5), (5, 1), (19, 1), (907, 1), (11443, 1)]),
  (155866867799, 11, [(2, 1), (1693, 1), (3823, 1), (12041, 1)]),
  (5073466546857451, 3, [(2, 1), (3, 1), (5, 2), (7, 1), (31, 1), (155866867799, 1)]),
  (4542977, 3, [(2, 9), (19, 1), (467, 1)]),
  (17666801, 6, [(2, 4), (5, 2), (29, 1), (1523, 1)]),
  (141334409, 3, [(2, 3), (17666801, 1)]),
  (923472380318069459, 2, [(2, 1), (67, 1), (1559, 1), (31277, 1), (141334409, 1)]),
  (6581868023, 5, [(2, 1), (191, 1), (383, 1), (44987, 1)]),
  (1778776160687843, 2, [(2, 1), (163, 1), (829, 1), (6581868023, 1)]),
  (11378501, 2, [(2, 2), (5, 3), (7, 1), (3251, 1)]),
  (4645169, 3, [(2, 4), (11, 1), (26393, 1)]),
  (2741119, 3, [(2, 1), (3, 1), (409, 1), (1117, 1)]),
  (3648489693619, 2, [(2, 1), (3, 1), (7, 1), (11, 1), (43, 1), (67, 1), (2741119, 1)]),
  (1830367931934795473989, 2, [(2, 2), (3, 3), (4645169, 1), (3648489693619, 1)]),
  (7804681, 21, [(2, 3), (3, 1), (5, 1), (13, 1), (5003, 1)]),
  (14432557, 2, [(2, 2), (3, 1), (811, 1), (1483, 1)]),
  (63883006907, 2, [(2, 1), (83, 1), (9689, 1), (39719, 1)]),
  (493496453, 2, [(2, 2), (6131, 1), (20123, 1)]),
  (328668637699, 2, [(2, 1), (3, 2), (37, 1), (493496453, 1)]),
  (823368070115768733505273, 5, [(2, 3), (3, 2), (43, 1), (271, 1), (607, 1), (4919, 1), (328668637699, 1)]),
  (48732577, 5, [(2, 5), (3, 1), (507631, 1)]),
  (2199803, 2, [(2, 1), (11, 1), (99991, 1)]),
  (624744053, 2, [(2, 2), (71, 1), (2199803, 1)]),
  (13640351, 7, [(2, 1), (5, 2), (272807, 1)]),
  (348635249, 3, [(2, 4), (13, 1), (59, 1), (28409, 1)]),
  (268449141731, 2, [(2, 1), (5, 1), (7, 1), (11, 1), (348635249, 1)]),
  (8649063757, 2, [(2, 2), (3, 2), (11071, 1), (21701, 1)]),
  (1951263379834229, 2, [(2, 2), (56401, 1), (8649063757, 1)]),
  (1982115882835268242353521749817, 3, [(2, 3), (11, 1), (43, 1), (268449141731, 1), (1951263379834229, 1)]),
  (2165393, 3, [(2, 4), (17, 1), (19, 1), (419, 1)]),
  (675602617, 5, [(2, 3), (3, 1), (13, 1), (2165393, 1)]),
  (1024091, 6, [(2, 1), (5, 1), (102409, 1)]),
  (1992623, 5, [(2, 1), (996311, 1)]),
  (667293251, 2, [(2, 1), (5, 3), (13, 1), (23, 1), (79, 1), (113, 1)]),
  (130434581, 2, [(2, 2), (5, 1), (281, 1), (23209, 1)]),
  (207178897, 15, [(2, 4), (3, 1), (179, 1), (24113, 1)]),
  (7932517, 2, [(2, 2), (3, 1), (23, 1), (41, 1), (701, 1)]),
  (3012918405723139, 3, [(2, 1), (3, 1), (11, 1), (89, 1), (64661, 1), (7932517, 1)]),
  (1817186740124195326154420433013, 2, [(2, 2), (3, 1), (41, 1), (61, 1), (97, 1), (207178897, 1), (3012918405723139, 1)]),
  (8293640281926827468568774856271333, 2, [(2, 2), (7, 1), (163, 1), (1817186740124195326154420433013, 1)]),
  (4055461, 6, [(2, 2), (3, 1), (5, 1), (257, 1), (263, 1)]),
  (7973036327, 5, [(2, 1), (983, 1), (4055461, 1)]),
  (111622508579, 2, [(2, 1), (7, 1), (7973036327, 1)]),
  (112068998613317, 2, [(2, 2), (251, 1), (111622508579, 1)]),
  (20373341982146953703549, 2, [(2, 2), (2423, 1), (18757, 1), (112068998613317, 1)]),
  (4685868655893799351816271, 11, [(2, 1), (5, 1), (23, 1), (20373341982146953703549, 1)]),
  (7789119605022351480194233615709309, 2, [(2, 2), (17, 1), (199, 1), (122839, 1), (4685868655893799351816271, 1)]),
  (52015740722339263184737092085706765503, 5, [(2, 1), (3, 2), (7, 1), (53, 1), (7789119605022351480194233615709309, 1)]),
  (20696411, 6, [(2, 1), (5, 1), (7, 1), (295663, 1)]),
  (2110898690160384409, 7, [(2, 3), (3, 1), (5437, 1), (781631, 1), (20696411, 1)]),
  (4249807, 3, [(2, 1), (3, 1), (11, 1), (19, 1), (3389, 1)]),
  (118994597, 2, [(2, 2), (7, 1), (4249807, 1)]),
  (6403924611094793, 3, [(2, 3), (739, 1), (9103, 1), (118994597, 1)]),
  (253327996016375185402367538710610995381, 2, [(2, 2), (5, 1), (937, 1), (6403924611094793, 1), (2110898690160384409, 1)]),
  (15335983944431, 19, [(2, 1), (5, 1), (127, 1), (37649, 1), (320741, 1)])]

theorem certs_ok : chkList base CERTS [] = true := by decide +kernel

theorem certs_prime : ∀ x ∈ CERTS, x.1.Prime :=
  chkList_sound base base_sound CERTS [] (by simp) certs_ok

def TT : List ℕ := [1, 1, 3, 7, 19, 51, 141, 393, 1107, 3139, 8953, 25653, 73789, 212941, 616227, 1787607, 5196627, 15134931, 44152809, 128996853, 377379369, 1105350729, 3241135527, 9513228123, 27948336381, 82176836301, 241813226151, 712070156203, 2098240353907, 6186675630819, 18252025766941, 53876592856681, 159114492071763, 470139239360787, 1389754816243449, 4109922421017093, 12159131877715993, 35986168879543609, 106542797484006471, 315544068167601787, 934837217271732457, 2770417140954208377, 8212609533895771131, 24352194654450483759, 72228808291130603703, 214285636273290835239, 635888739568958641449, 1887427033736750828037, 5603455843421135356413, 16639279789182494873661, 49419934162239477797703, 146809908211050225267003, 436205201395400255875959, 1296299845800770981294871, 3852976120787983994126457, 11454090403374820987810053, 34056162405439687297817523, 101274272624239554221148579, 301209398674443711437222121, 895986831890298248688726117, 2665608276005367141972445389, 7931413625195132933485845789, 23602745006580379641930911907, 70247397779505431442376687383, 209099036316263774148543463251, 622481170130201072339975857491, 1853323414677693582356103222201, 5518556505043478489204133557253, 16434163743104205972001982027817, 48945883475857185941477025847689, 145790709970953135458138812465527, 434297544166681706300109126558507, 1293860694995118081298599613236441, 3855042059099936580124938565149609, 11487117228265155906523774113186123, 34231997388422588678130382724372607, 102021486605414091702178117984830807, 304080296820632548688921809257611271, 906402684782675643974179816531098249, 2702025455277317626546252336223588133, 8055493546032345378034184224717759977, 24017537903429183163390175566336055657, 71613946462741668079206163218526740811, 213549584224047642063409640004525083439, 636841109936174185432282672882962469003, 1899301680043216978094529423510129156331, 5664826399082726983016239686109157154981, 16896951729798410901266644332902270231553, 50403252759946746026010242231049855772407, 150361471855925331736384348076202514751079, 448581910545737950775083699792561795907509, 1338361793515147347902350809264047956506049, 3993294236872374187257913566724892894819097, 11915562245500751534018955195709488403625833, 35556800340383329096877686241637440948218711, 106109724395406959283191874366942653358271803, 316673390172208104330206131072424140225752573, 945129535351684210405041681594405600317036349, 2820940978915214075398705225030454253750164151, 8420135921613053845582092764846007419010010347, 25134265191388162956642519120384003897467908119]

def PW : List ℕ := [0, 0, 3, 7, 19, 17, 47, 131, 41, 43, 1279, 503, 113, 2917, 569, 198623, 14083, 26693, 201611, 42998951, 41931041, 52635749, 1296973, 169097, 1451, 1304394227, 107, 233, 173, 2062225210273, 719, 191, 31551555041, 6301, 563, 3769, 967, 9539, 5073466546857451, 4542977, 9739, 923472380318069459, 1778776160687843, 6997, 179, 5167, 11378501, 109, 293, 853, 1830367931934795473989, 193, 7804681, 14432557, 63883006907, 401, 11677, 823368070115768733505273, 48732577, 8431, 2749, 199, 22699, 409, 11311, 709, 52361, 624744053, 72383, 691, 3331, 15427, 300397, 20249, 13640351, 477031, 1982115882835268242353521749817, 675602617, 457, 1024091, 1992623, 667293251, 3119, 130434581, 509, 8293640281926827468568774856271333, 2659, 131861, 52015740722339263184737092085706765503, 269, 277, 383, 5801, 5501, 947, 253327996016375185402367538710610995381, 673, 15335983944431, 283, 2621, 937]

def isPr (p : ℕ) : Bool := base p || (CERTS.map (fun x => x.1)).contains p

theorem isPr_sound (p : ℕ) (h : isPr p = true) : p.Prime := by
  simp only [isPr, Bool.or_eq_true, List.contains_iff_mem, List.mem_map] at h
  rcases h with h | ⟨x, hx, rfl⟩
  · exact base_sound p h
  · exact certs_prime x hx

theorem TT_eq : (List.range 101).all (fun n => Nat.beq (centralTrinomial n) (TT.getD n 0)) = true := by
  decide +kernel

def good (n : ℕ) : Bool :=
  isPr (PW.getD n 0) && Nat.beq (TT.getD n 0 % PW.getD n 0) 0 &&
    (List.range' 1 (n - 1)).all (fun k => !(Nat.beq (TT.getD k 0 % PW.getD n 0) 0))

theorem all_good : (List.range' 2 99).all good = true := by decide +kernel

theorem main : OMA.R_oeis_a242170_R1.H1 := by
  intro n h1 h100
  have hT : ∀ m ≤ 100, centralTrinomial m = TT.getD m 0 := by
    intro m hm
    have := List.all_eq_true.mp TT_eq m (List.mem_range.mpr (by omega))
    simpa using this
  have hg := List.all_eq_true.mp all_good n (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  simp only [good, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, List.mem_range'_1,
    Bool.not_eq_true', Bool.eq_false_iff] at hg
  obtain ⟨⟨hp, hd⟩, hk⟩ := hg
  refine ⟨PW.getD n 0, isPr_sound _ hp, ?_, ?_⟩
  · rw [hT n h100]; exact Nat.dvd_of_mod_eq_zero hd
  · intro k hk0 hkn hdvd
    rw [hT k (by omega)] at hdvd
    exact hk k ⟨hk0, by omega⟩ (by rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hdvd)

end OMA.P_oeis_a242170_R1_H1

theorem OMA.solution : OMA.R_oeis_a242170_R1.H1 := OMA.P_oeis_a242170_R1_H1.main
