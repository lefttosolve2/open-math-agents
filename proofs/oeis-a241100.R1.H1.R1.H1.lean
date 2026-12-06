import OMAReductions.R_oeis_a241100_R1_H1_R1
import Mathlib

namespace A241100H1

open OMA.S_oeis_a241100

def noDiv6 (m d : ℕ) : ℕ → Bool
  | 0 => false
  | f + 1 =>
    if m < d * d then true
    else if m % d == 0 || m % (d + 2) == 0 then false
    else noDiv6 m (d + 6) f

lemma noDiv6_sound (m : ℕ) (hm : 5 ≤ m) :
    ∀ f d, 5 ≤ d → d % 6 = 5 → (∀ q, 2 ≤ q → q < d → q.Prime → ¬ q ∣ m) →
    noDiv6 m d f = true → m.Prime := by
  intro f
  induction f with
  | zero => intro _ _ _ _ h; simp [noDiv6] at h
  | succ f ih =>
    intro d hd hmod hno h
    unfold noDiv6 at h
    by_cases hlt : m < d * d
    · by_contra hnp
      have hqp : m.minFac.Prime := Nat.minFac_prime (by omega)
      have hqd : m.minFac ∣ m := Nat.minFac_dvd m
      have hqsq : m.minFac * m.minFac ≤ m := by
        simpa [Nat.pow_two] using Nat.minFac_sq_le_self (by omega) hnp
      have hq_lt : m.minFac < d := by nlinarith
      exact hno m.minFac hqp.two_le hq_lt hqp hqd
    · rw [if_neg hlt] at h
      by_cases hdiv : (m % d == 0 || m % (d + 2) == 0) = true
      · simp [hdiv] at h
      · rw [if_neg hdiv] at h
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hdiv
        refine ih (d + 6) (by omega) (by omega) (fun q hq2 hqd6 hqp hqdvd => ?_) h
        by_cases hq_lt_d : q < d
        · exact hno q hq2 hq_lt_d hqp hqdvd
        · have hge : d ≤ q := by omega
          have h2 : ¬ 2 ∣ q := fun h2d => by
            rcases hqp.eq_one_or_self_of_dvd 2 h2d with h1 | h2q <;> omega
          have h3 : ¬ 3 ∣ q := fun h3d => by
            rcases hqp.eq_one_or_self_of_dvd 3 h3d with h1 | h3q <;> omega
          have hq2' : q % 2 ≠ 0 := fun h0 => h2 (Nat.dvd_of_mod_eq_zero h0)
          have hq3' : q % 3 ≠ 0 := fun h0 => h3 (Nat.dvd_of_mod_eq_zero h0)
          rcases eq_or_lt_of_le hge with rfl | hq_gt_d
          · exact hdiv.1 (Nat.mod_eq_zero_of_dvd hqdvd)
          · have hq_ge2 : d + 2 ≤ q := by omega
            rcases eq_or_lt_of_le hq_ge2 with rfl | hq_gt2
            · exact hdiv.2 (Nat.mod_eq_zero_of_dvd hqdvd)
            · omega

def isPrimeSmall (m : ℕ) : Bool :=
  if m < 2 then false
  else if m == 2 || m == 3 then true
  else if m % 2 == 0 || m % 3 == 0 then false
  else noDiv6 m 5 6

lemma isPrimeSmall_sound (m : ℕ) (h : isPrimeSmall m = true) : m.Prime := by
  unfold isPrimeSmall at h
  rcases eq_or_ne m 2 with rfl | hne2; · decide
  rcases eq_or_ne m 3 with rfl | hne3; · decide
  by_cases hm2 : m < 2
  · rw [if_pos hm2] at h; contradiction
  by_cases hm6 : m % 2 = 0 ∨ m % 3 = 0
  · rw [if_neg hm2, if_neg (by simp [hne2, hne3]), if_pos (by simp [hm6])] at h; contradiction
  rw [if_neg hm2, if_neg (by simp [hne2, hne3]), if_neg (by simp [hm6])] at h
  refine noDiv6_sound m (by omega) 6 5 (by decide) (by decide) (fun q hq2 hq5 hq hqdvd => ?_) h
  have hq4 : q ≠ 4 := fun h4 => absurd (h4 ▸ hq) (by decide)
  have hq23 : q = 2 ∨ q = 3 := by omega
  rcases hq23 with rfl | rfl
  · exact hm6 (Or.inl (Nat.mod_eq_zero_of_dvd hqdvd))
  · exact hm6 (Or.inr (Nat.mod_eq_zero_of_dvd hqdvd))

def powMod : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | k + 1, a, e, p =>
    if e == 0 then 1 % p
    else
      let r := powMod k ((a * a) % p) (e / 2) p
      if e % 2 == 0 then r else (a * r) % p

lemma powMod_lt (k a e p : ℕ) (hp : 1 < p) : powMod k a e p < p := by
  induction k generalizing a e with
  | zero => exact hp
  | succ k ih =>
    unfold powMod
    by_cases he0 : e = 0
    · rw [if_pos (by simp [he0])]; exact Nat.mod_lt _ (by omega)
    · rw [if_neg (by simp [he0])]
      by_cases hm : e % 2 = 0
      · rw [if_pos (by simp [hm])]; exact ih _ _
      · rw [if_neg (by simp [hm])]; exact Nat.mod_lt _ (by omega)

lemma powMod_spec (k a e p : ℕ) (hp : 1 < p) (he : e < 2 ^ k) :
    ((powMod k a e p : ℕ) : ZMod p) = (a : ZMod p) ^ e := by
  induction k generalizing a e with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0
    simp [powMod]
  | succ k ih =>
    unfold powMod
    by_cases he0 : e = 0
    · subst he0
      rw [if_pos (by decide), Nat.mod_eq_of_lt hp]
      simp
    · rw [if_neg (by simp [he0])]
      have he2 : e / 2 < 2 ^ k := by omega
      have hih := ih ((a * a) % p) (e / 2) he2
      rw [ZMod.natCast_mod] at hih
      have hsq : (((a * a : ℕ) : ZMod p) ^ (e / 2)) = (a : ZMod p) ^ (2 * (e / 2)) := by
        push_cast
        rw [← sq, ← pow_mul]
      rw [hsq] at hih
      by_cases hm : e % 2 = 0
      · rw [if_pos (by simp [hm]), hih, show 2 * (e / 2) = e by omega]
      · rw [if_neg (by simp [hm]), ZMod.natCast_mod]
        push_cast
        conv_rhs => rw [show e = 2 * (e / 2) + 1 by omega, pow_add, pow_one]
        rw [hih, mul_comm]

def prodPow : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q, e) :: rest => q ^ e * prodPow rest

lemma prime_dvd_prodPow (r : ℕ) (hr : r.Prime) :
    ∀ facs : List (ℕ × ℕ), (∀ qe ∈ facs, qe.1.Prime) → r ∣ prodPow facs →
    ∃ qe ∈ facs, qe.1 = r := by
  intro facs hfac hdvd
  induction facs with
  | nil => simp [prodPow] at hdvd; exact absurd hdvd hr.ne_one
  | cons qe rest ih =>
    rcases qe with ⟨q, e⟩
    simp only [prodPow] at hdvd
    rcases hr.dvd_mul.mp hdvd with hq | hrest
    · have hqr : r ∣ q := hr.dvd_of_dvd_pow hq
      have hqp : q.Prime := hfac (q, e) (by simp)
      rcases hqp.eq_one_or_self_of_dvd r hqr with h1 | rfl
      · exact absurd h1 hr.ne_one
      · exact ⟨(r, e), by simp, rfl⟩
    · obtain ⟨x, hx1, hx2⟩ := ih (fun y hy => hfac y (by simp [hy])) hrest
      exact ⟨x, by simp [hx1], hx2⟩

def memBool (x : ℕ) : List ℕ → Bool
  | [] => false
  | a :: t => (x == a) || memBool x t

lemma memBool_sound (x : ℕ) : ∀ l : List ℕ, memBool x l = true → x ∈ l
  | [], h => by simp [memBool] at h
  | a :: t, h => by
    simp only [memBool, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | ht
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (memBool_sound x t ht)

def checkPrattStep (acc : List ℕ) (p a : ℕ) (facs : List (ℕ × ℕ)) : Bool :=
  decide (1 < p) && decide (p - 1 < 2 ^ 110) &&
  (p - 1 == prodPow facs) &&
  (powMod 110 a (p - 1) p == 1) &&
  facs.all fun qe =>
    (isPrimeSmall qe.1 || memBool qe.1 acc) &&
    !(powMod 110 a ((p - 1) / qe.1) p == 1)

lemma checkPrattStep_sound (acc : List ℕ) (hacc : ∀ q ∈ acc, q.Prime)
    (p a : ℕ) (facs : List (ℕ × ℕ)) (h : checkPrattStep acc p a facs = true) :
    p.Prime := by
  unfold checkPrattStep at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨⟨⟨⟨hp1, hp2⟩, hfacEq⟩, hpow1⟩, hall⟩
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [← powMod_spec 110 a (p - 1) p hp1 hp2, hpow1]
    simp
  · intro q hq hqdvd
    rw [hfacEq] at hqdvd
    have hqfacs : ∀ qe ∈ facs, qe.1.Prime := by
      intro qe hmem
      have hqe := (hall qe hmem).1
      rcases hqe with hsmall | hmemAcc
      · exact isPrimeSmall_sound _ hsmall
      · exact hacc _ (memBool_sound _ _ hmemAcc)
    obtain ⟨qe, hqemem, rfl⟩ := prime_dvd_prodPow q hq facs hqfacs hqdvd
    have hnot1 : powMod 110 a ((p - 1) / qe.1) p ≠ 1 := by
      intro heq1
      have hbad := (hall qe hqemem).2
      simp [heq1] at hbad
    have hltExp : (p - 1) / qe.1 < 2 ^ 110 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hp2
    rw [← powMod_spec 110 a ((p - 1) / qe.1) p hp1 hltExp]
    intro hcast
    have hv := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt (powMod_lt 110 a ((p - 1) / qe.1) p hp1),
      ZMod.val_one'' (by omega : p ≠ 1)] at hv
    exact hnot1 hv

def checkPrattList (acc : List ℕ) : List (ℕ × ℕ × List (ℕ × ℕ)) → Option (List ℕ)
  | [] => some acc
  | (p, a, facs) :: rest =>
    if checkPrattStep acc p a facs then checkPrattList (p :: acc) rest else none

lemma checkPrattList_sound (acc : List ℕ) (hacc : ∀ q ∈ acc, q.Prime)
    (certs : List (ℕ × ℕ × List (ℕ × ℕ))) (res : List ℕ)
    (h : checkPrattList acc certs = some res) :
    ∀ q ∈ res, q.Prime := by
  induction certs generalizing acc with
  | nil => simp [checkPrattList] at h; subst h; exact hacc
  | cons c rest ih =>
    rcases c with ⟨p, a, facs⟩
    unfold checkPrattList at h
    by_cases hc : checkPrattStep acc p a facs = true
    · rw [if_pos hc] at h
      refine ih (p :: acc) (fun q hq => ?_) h
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact checkPrattStep_sound acc hacc q a facs hc
      · exact hacc q hq
    · rw [if_neg hc] at h; contradiction

def certs0 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (1049, 3, [(2, 3), (131, 1)]),
  (1117, 2, [(2, 2), (3, 2), (31, 1)]),
  (1567, 3, [(2, 1), (3, 3), (29, 1)]),
  (1601, 3, [(2, 6), (5, 2)]),
  (1709, 3, [(2, 2), (7, 1), (61, 1)]),
  (1873, 10, [(2, 4), (3, 2), (13, 1)]),
  (1879, 6, [(2, 1), (3, 1), (313, 1)]),
  (2309, 2, [(2, 2), (577, 1)]),
  (2441, 6, [(2, 3), (5, 1), (61, 1)]),
  (2741, 2, [(2, 2), (5, 1), (137, 1)]),
  (3301, 6, [(2, 2), (3, 1), (5, 2), (11, 1)]),
  (3541, 7, [(2, 2), (3, 1), (5, 1), (59, 1)]),
  (3691, 2, [(2, 1), (3, 2), (5, 1), (41, 1)]),
  (4003, 2, [(2, 1), (3, 1), (23, 1), (29, 1)]),
  (4093, 2, [(2, 2), (3, 1), (11, 1), (31, 1)]),
  (4337, 3, [(2, 4), (271, 1)]),
  (4651, 3, [(2, 1), (3, 1), (5, 2), (31, 1)]),
  (4943, 7, [(2, 1), (7, 1), (353, 1)]),
  (5431, 3, [(2, 1), (3, 1), (5, 1), (181, 1)]),
  (5801, 3, [(2, 3), (5, 2), (29, 1)]),
  (6451, 3, [(2, 1), (3, 1), (5, 2), (43, 1)]),
  (6761, 3, [(2, 3), (5, 1), (13, 2)]),
  (8093, 2, [(2, 2), (7, 1), (17, 2)]),
  (8779, 11, [(2, 1), (3, 1), (7, 1), (11, 1), (19, 1)]),
  (8999, 7, [(2, 1), (11, 1), (409, 1)]),
  (9013, 5, [(2, 2), (3, 1), (751, 1)]),
  (9091, 3, [(2, 1), (3, 2), (5, 1), (101, 1)]),
  (9901, 2, [(2, 2), (3, 2), (5, 2), (11, 1)]),
  (10111, 12, [(2, 1), (3, 1), (5, 1), (337, 1)]),
  (10973, 2, [(2, 2), (13, 1), (211, 1)]),
  (11027, 2, [(2, 1), (37, 1), (149, 1)]),
  (11177, 3, [(2, 3), (11, 1), (127, 1)]),
  (12703, 3, [(2, 1), (3, 1), (29, 1), (73, 1)]),
  (13523, 2, [(2, 1), (6761, 1)]),
  (15601, 23, [(2, 4), (3, 1), (5, 2), (13, 1)])
]
def certs1 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (16141, 6, [(2, 2), (3, 1), (5, 1), (269, 1)]),
  (16453, 2, [(2, 2), (3, 2), (457, 1)]),
  (17029, 10, [(2, 2), (3, 2), (11, 1), (43, 1)]),
  (21649, 14, [(2, 4), (3, 1), (11, 1), (41, 1)]),
  (26183, 5, [(2, 1), (13, 1), (19, 1), (53, 1)]),
  (27793, 5, [(2, 4), (3, 2), (193, 1)]),
  (27961, 13, [(2, 3), (3, 1), (5, 1), (233, 1)]),
  (30559, 7, [(2, 1), (3, 1), (11, 1), (463, 1)]),
  (45979, 2, [(2, 1), (3, 1), (79, 1), (97, 1)]),
  (46271, 7, [(2, 1), (5, 1), (7, 1), (661, 1)]),
  (52579, 2, [(2, 1), (3, 2), (23, 1), (127, 1)]),
  (57271, 3, [(2, 1), (3, 1), (5, 1), (23, 1), (83, 1)]),
  (60719, 7, [(2, 1), (7, 1), (4337, 1)]),
  (85853, 2, [(2, 2), (13, 2), (127, 1)]),
  (89417, 3, [(2, 3), (11177, 1)]),
  (101111, 17, [(2, 1), (5, 1), (10111, 1)]),
  (105667, 3, [(2, 1), (3, 1), (11, 1), (1601, 1)]),
  (110063, 5, [(2, 1), (113, 1), (487, 1)]),
  (167597, 2, [(2, 2), (11, 1), (13, 1), (293, 1)]),
  (169471, 3, [(2, 1), (3, 2), (5, 1), (7, 1), (269, 1)]),
  (171707, 2, [(2, 1), (85853, 1)]),
  (180629, 2, [(2, 2), (7, 1), (6451, 1)]),
  (237791, 7, [(2, 1), (5, 1), (7, 1), (43, 1), (79, 1)]),
  (282413, 2, [(2, 2), (13, 1), (5431, 1)]),
  (333667, 2, [(2, 1), (3, 3), (37, 1), (167, 1)]),
  (343627, 2, [(2, 1), (3, 1), (57271, 1)]),
  (361967, 5, [(2, 1), (11, 1), (16453, 1)]),
  (485753, 3, [(2, 3), (60719, 1)]),
  (500693, 2, [(2, 2), (41, 1), (43, 1), (71, 1)]),
  (513239, 11, [(2, 1), (11, 1), (41, 1), (569, 1)]),
  (649063, 3, [(2, 1), (3, 2), (107, 1), (337, 1)]),
  (1007249, 3, [(2, 4), (11, 1), (59, 1), (97, 1)]),
  (1111151, 13, [(2, 1), (5, 2), (71, 1), (313, 1)]),
  (2014499, 2, [(2, 1), (1007249, 1)]),
  (2880131, 2, [(2, 1), (5, 1), (11, 1), (26183, 1)])
]
def certs2 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (11110111, 3, [(2, 1), (3, 1), (5, 1), (11, 1), (131, 1), (257, 1)]),
  (12426173, 2, [(2, 2), (11, 1), (282413, 1)]),
  (41540033, 3, [(2, 6), (649063, 1)]),
  (77384869, 2, [(2, 2), (3, 1), (11, 1), (313, 1), (1873, 1)]),
  (101111111, 17, [(2, 1), (5, 1), (29, 1), (151, 1), (2309, 1)]),
  (261597569, 3, [(2, 7), (131, 1), (15601, 1)]),
  (462962963, 5, [(2, 1), (7, 1), (11, 1), (751, 1), (4003, 1)]),
  (620160461, 2, [(2, 2), (5, 1), (2441, 1), (12703, 1)]),
  (1058313049, 7, [(2, 3), (3, 1), (13, 1), (919, 1), (3691, 1)]),
  (1111111121, 11, [(2, 4), (5, 1), (7, 1), (109, 2), (167, 1)]),
  (1155792221, 3, [(2, 2), (5, 1), (11, 1), (31, 1), (169471, 1)]),
  (1372737979, 2, [(2, 1), (3, 2), (157, 1), (485753, 1)]),
  (2444774557, 2, [(2, 2), (3, 1), (7, 1), (17, 1), (37, 1), (46271, 1)]),
  (5417411561, 3, [(2, 3), (5, 1), (11, 1), (443, 1), (27793, 1)]),
  (7530510461, 2, [(2, 2), (5, 1), (11, 1), (311, 1), (110063, 1)]),
  (11111111113, 5, [(2, 3), (3, 1), (462962963, 1)]),
  (12094507153, 5, [(2, 4), (3, 2), (7, 1), (13, 1), (19, 1), (31, 1), (1567, 1)]),
  (35132730527, 5, [(2, 1), (227, 1), (77384869, 1)]),
  (99661689493, 2, [(2, 2), (3, 1), (45979, 1), (180629, 1)]),
  (101111111111, 17, [(2, 1), (5, 1), (101, 1), (421, 1), (237791, 1)]),
  (152564573173, 2, [(2, 2), (3, 1), (11, 1), (1155792221, 1)]),
  (227639380841, 3, [(2, 3), (5, 1), (137, 1), (41540033, 1)]),
  (460726834553, 3, [(2, 3), (167597, 1), (343627, 1)]),
  (921453669107, 2, [(2, 1), (460726834553, 1)]),
  (1111111118111, 7, [(2, 1), (5, 1), (7, 1), (1709, 1), (1879, 1), (4943, 1)]),
  (4307451983693, 2, [(2, 2), (11, 1), (13, 1), (7530510461, 1)]),
  (6193793761249, 7, [(2, 5), (3, 1), (47, 1), (1372737979, 1)]),
  (11111111111411, 6, [(2, 1), (5, 1), (89417, 1), (12426173, 1)]),
  (20286739273987, 2, [(2, 1), (3, 2), (461, 1), (2444774557, 1)]),
  (82082386386157, 5, [(2, 2), (3, 1), (13, 1), (29, 1), (105667, 1), (171707, 1)]),
  (111111111116111, 7, [(2, 1), (5, 1), (7, 1), (293, 1), (5417411561, 1)]),
  (111488287702483, 3, [(2, 1), (3, 2), (6193793761249, 1)]),
  (1111111111111181, 2, [(2, 2), (5, 1), (9013, 1), (17029, 1), (361967, 1)]),
  (10207674323697743, 5, [(2, 1), (53, 1), (2741, 1), (35132730527, 1)]),
  (11111111101111111, 3, [(2, 1), (3, 1), (5, 1), (37, 1), (16141, 1), (620160461, 1)])
]
def certs3 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (101111111111111111, 17, [(2, 1), (5, 1), (10973, 1), (921453669107, 1)]),
  (1111111111111111111, 3, [(2, 1), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (19, 1), (37, 1), (52579, 1), (333667, 1)]),
  (2710027100271002711, 11, [(2, 1), (5, 1), (11, 1), (101, 1), (271, 1), (3541, 1), (9091, 1), (27961, 1)]),
  (11011111111111111111, 3, [(2, 1), (3, 2), (5, 1), (11, 1), (11027, 1), (500693, 1), (2014499, 1)]),
  (111111111111111119111, 11, [(2, 1), (5, 1), (8093, 1), (8999, 1), (152564573173, 1)]),
  (1111111111111111111511, 11, [(2, 1), (5, 1), (41, 1), (2710027100271002711, 1)]),
  (11111111111111111111111, 11, [(2, 1), (5, 1), (11, 2), (23, 1), (4093, 1), (8779, 1), (21649, 1), (513239, 1)]),
  (105920982946721745577799, 13, [(2, 1), (47, 1), (261597569, 1), (4307451983693, 1)]),
  (111011111111111111111111, 23, [(2, 1), (5, 1), (73, 1), (137, 1), (13523, 1), (82082386386157, 1)]),
  (363592104162803465791129, 11, [(2, 3), (3, 1), (7, 1), (3301, 1), (2880131, 1), (227639380841, 1)]),
  (1111111111111111111118111, 11, [(2, 1), (5, 1), (7, 1), (29, 1), (4651, 1), (5801, 1), (20286739273987, 1)]),
  (11111111111101111111111111, 3, [(2, 1), (3, 1), (5, 1), (7, 1), (11, 2), (13, 1), (37, 1), (101, 1), (859, 1), (9901, 1), (1058313049, 1)]),
  (111111111111111111111111191, 7, [(2, 1), (5, 1), (99661689493, 1), (111488287702483, 1)]),
  (1111111111111111111111111511, 11, [(2, 1), (5, 1), (1049, 1), (105920982946721745577799, 1)]),
  (11111111111111111111111011111, 6, [(2, 1), (3, 2), (5, 1), (12094507153, 1), (10207674323697743, 1)]),
  (111110111111111111111111111111, 29, [(2, 1), (5, 1), (30559, 1), (363592104162803465791129, 1)])
]
def acc0 : List ℕ := (checkPrattList [] certs0).getD []
private lemma chk0 : (checkPrattList [] certs0).isSome = true := by decide +kernel
lemma acc0_prime : ∀ q ∈ acc0, q.Prime := by
  have h := Option.isSome_iff_exists.mp chk0
  rcases h with ⟨res, hres⟩
  have hp := checkPrattList_sound [] (fun _ hx => by simp at hx) certs0 res hres
  simpa [acc0, hres] using hp
def acc1 : List ℕ := (checkPrattList acc0 certs1).getD []
private lemma chk1 : (checkPrattList acc0 certs1).isSome = true := by decide +kernel
lemma acc1_prime : ∀ q ∈ acc1, q.Prime := by
  have h := Option.isSome_iff_exists.mp chk1
  rcases h with ⟨res, hres⟩
  have hp := checkPrattList_sound acc0 acc0_prime certs1 res hres
  simpa [acc1, hres] using hp
def acc2 : List ℕ := (checkPrattList acc1 certs2).getD []
private lemma chk2 : (checkPrattList acc1 certs2).isSome = true := by decide +kernel
lemma acc2_prime : ∀ q ∈ acc2, q.Prime := by
  have h := Option.isSome_iff_exists.mp chk2
  rcases h with ⟨res, hres⟩
  have hp := checkPrattList_sound acc1 acc1_prime certs2 res hres
  simpa [acc2, hres] using hp
def acc3 : List ℕ := (checkPrattList acc2 certs3).getD []
private lemma chk3 : (checkPrattList acc2 certs3).isSome = true := by decide +kernel
lemma acc3_prime : ∀ q ∈ acc3, q.Prime := by
  have h := Option.isSome_iff_exists.mp chk3
  rcases h with ⟨res, hres⟩
  have hp := checkPrattList_sound acc2 acc2_prime certs3 res hres
  simpa [acc3, hres] using hp
def prattPrime (p : ℕ) : Bool := isPrimeSmall p || memBool p acc3

lemma prattPrime_sound (p : ℕ) (h : prattPrime p = true) : p.Prime := by
  unfold prattPrime at h
  simp only [Bool.or_eq_true] at h
  rcases h with h1 | h2
  · exact isPrimeSmall_sound p h1
  · exact acc3_prime p (memBool_sound _ _ h2)

def allDigit (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => d + 10 * allDigit d n

lemma allDigit_succ_top (d n : ℕ) : allDigit d (n + 1) = allDigit d n + d * 10 ^ n := by
  induction n with
  | zero => simp [allDigit]
  | succ n ih =>
    change d + 10 * allDigit d (n + 1) = (d + 10 * allDigit d n) + d * 10 ^ (n + 1)
    rw [ih, pow_succ']
    ring

lemma allDigit_le_pow (d n : ℕ) (hd : d ≤ 9) : allDigit d n < 10 ^ n := by
  induction n with
  | zero => simp [allDigit]
  | succ n ih =>
    simp only [allDigit, pow_succ']
    omega

lemma allDigit1_lt (n : ℕ) (hn : 1 ≤ n) : allDigit 1 n < 2 * 10 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  clear hn
  induction m with
  | zero => decide
  | succ m ih =>
    change 1 + 10 * allDigit 1 (m + 1) < 2 * 10 ^ (m + 1)
    change allDigit 1 (m + 1) < 2 * 10 ^ m at ih
    rw [pow_succ']
    omega

lemma pow_mul_le_allDigit (d n k : ℕ) (hk : k < n) : d * 10 ^ k ≤ allDigit d n := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero =>
      simp only [pow_zero, mul_one, allDigit]
      omega
    | succ k =>
      simp only [allDigit, pow_succ']
      have := ih k (by omega)
      nlinarith

lemma ofDigits_all_eq (d : ℕ) (l : List ℕ) (h : l.count d = l.length) :
    Nat.ofDigits 10 l = allDigit d l.length := by
  induction l with
  | nil => simp [Nat.ofDigits, allDigit]
  | cons a t ih =>
    by_cases ha : a = d
    · subst ha
      have ht : t.count a = t.length := by
        have h1 : t.count a ≤ t.length := List.count_le_length
        simp only [List.count_cons_self, List.length_cons] at h
        omega
      simp only [Nat.ofDigits, Nat.cast_id, List.length_cons, allDigit, ih ht]
    · have ht : t.count d ≤ t.length := List.count_le_length
      simp only [List.count_cons, beq_iff_eq, ha, ↓reduceIte, Nat.add_zero, List.length_cons] at h
      omega

lemma ofDigits_almost_eq (d : ℕ) (l : List ℕ) (hl10 : ∀ x ∈ l, x < 10)
    (hc : l.length - 1 ≤ l.count d) :
    Nat.ofDigits 10 l = allDigit d l.length ∨
      ∃ k < l.length, ∃ e < 10, e ≠ d ∧
        Nat.ofDigits 10 l + d * 10 ^ k = allDigit d l.length + e * 10 ^ k := by
  induction l with
  | nil => left; simp [Nat.ofDigits, allDigit]
  | cons a t ih =>
    have ha10 : a < 10 := hl10 a (by simp)
    have ht10 : ∀ x ∈ t, x < 10 := fun x hx => hl10 x (by simp [hx])
    by_cases had : a = d
    · subst had
      simp only [List.length_cons, List.count_cons_self, Nat.add_sub_cancel] at hc
      have hc' : t.length - 1 ≤ t.count a := by omega
      rcases ih ht10 hc' with hEq | ⟨k, hk, e, he10, hed, hform⟩
      · left; simp only [Nat.ofDigits, Nat.cast_id, List.length_cons, allDigit, hEq]
      · right; refine ⟨k + 1, by simp; omega, e, he10, hed, ?_⟩
        simp only [Nat.ofDigits, Nat.cast_id, List.length_cons, allDigit, pow_succ']
        nlinarith
    · simp only [List.length_cons, Nat.add_sub_cancel, List.count_cons, beq_iff_eq, had,
        ↓reduceIte, Nat.add_zero] at hc
      have ht : t.count d = t.length := le_antisymm List.count_le_length hc
      right
      refine ⟨0, by simp, a, ha10, had, ?_⟩
      simp only [Nat.ofDigits, Nat.cast_id, List.length_cons, allDigit, ofDigits_all_eq d t ht, pow_zero, mul_one]
      omega

def cand29 (n : ℕ) : List ℕ :=
  ([2, 3, 4, 5, 6, 7, 8, 9]).map fun d => 10 ^ (n - 1) + allDigit d (n - 1)

def cand1 (n : ℕ) : List ℕ :=
  [allDigit 1 n] ++
  ((List.range (n - 1)).flatMap fun k =>
    ([0, 2, 3, 4, 5, 6, 7, 8, 9]).map fun e =>
      if e == 0 then allDigit 1 n - 10 ^ k else allDigit 1 n + (e - 1) * 10 ^ k)

lemma cand_mem_of_lt {n q p : ℕ} (hn : 2 ≤ n) (hq : IsCandidate n q)
    (hqp : q < p) (hp2 : p < 2 * 10 ^ (n - 1)) :
    q ∈ cand29 n ++ cand1 n := by
  rcases hq with ⟨hqPrime, hlen, d, hcnt⟩
  have hq0 : q ≠ 0 := hqPrime.ne_zero
  have hpow : 10 ^ (n - 1) ≤ q := by
    have h1 := Nat.base_pow_length_digits_le 10 q (by decide) hq0
    rw [hlen] at h1
    have : 10 ^ n = 10 * 10 ^ (n - 1) := by
      cases n with | zero => omega | succ m => simp [pow_succ']
    omega
  have hlt10 : ∀ x ∈ Nat.digits 10 q, x < 10 := fun _ hx => Nat.digits_lt_base (by decide) hx
  have hcnt' : (Nat.digits 10 q).length - 1 ≤ (Nat.digits 10 q).count d := by omega
  have hof := ofDigits_almost_eq d (Nat.digits 10 q) hlt10 hcnt'
  rw [Nat.ofDigits_digits, hlen] at hof
  have hd10 : d < 10 := by
    have hpos : 0 < (Nat.digits 10 q).count d := by omega
    have hmem : d ∈ Nat.digits 10 q := List.count_pos_iff.mp hpos
    exact hlt10 d hmem
  have hq2pow : q < 2 * 10 ^ (n - 1) := lt_trans hqp hp2
  by_cases hd0 : d = 0
  · subst hd0
    have had0 : ∀ m, allDigit 0 m = 0 := fun m => by induction m <;> simp [allDigit, *]
    rcases hof with hEq | ⟨k, hk, e, he10, _, hform⟩
    · rw [had0] at hEq; exact absurd hEq hq0
    · simp only [had0, Nat.zero_mul, Nat.add_zero, Nat.zero_add] at hform
      subst hform
      have hk_eq : k = n - 1 := by
        by_contra hne
        have hkm : k ≤ n - 2 := by omega
        have hpowk : 10 ^ k ≤ 10 ^ (n - 2) := Nat.pow_le_pow_right (by decide) hkm
        have h10 : 10 ^ (n - 1) = 10 * 10 ^ (n - 2) := by
          have : n - 1 = (n - 2) + 1 := by omega
          rw [this, pow_succ']
        nlinarith
      subst hk_eq
      have h2dvd : 2 ∣ e * 10 ^ (n - 1) := by
        refine dvd_mul_of_dvd_right (dvd_trans (by decide : 2 ∣ 10) ?_) _
        exact dvd_pow_self 10 (by omega)
      rcases hqPrime.eq_one_or_self_of_dvd 2 h2dvd with h1 | h2q
      · omega
      · have h10 : 10 ≤ 10 ^ (n - 1) := by
          calc 10 = 10 ^ 1 := by norm_num
            _ ≤ 10 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        nlinarith
  · by_cases hd1 : d = 1
    · subst hd1
      simp only [List.mem_append]; right
      rcases hof with hEq | ⟨k, hk, e, he10, hed, hform⟩
      · simp [cand1, hEq]
      · have hk_lt : k < n - 1 := by
          by_contra hge
          obtain rfl : k = n - 1 := by omega
          rcases (by omega : e = 0 ∨ 2 ≤ e) with rfl | he2
          · have halt : allDigit 1 n < 2 * 10 ^ (n - 1) := allDigit1_lt n (by omega)
            omega
          · have hbig : 10 ^ (n - 1) ≤ allDigit 1 n := by
              simpa using pow_mul_le_allDigit 1 n (n - 1) (by omega)
            nlinarith
        simp only [cand1, List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_range, List.mem_map]
        right
        refine ⟨k, hk_lt, e, ?_, ?_⟩
        · rcases (by omega : e = 0 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 ∨ e = 8 ∨ e = 9) with
            h | h | h | h | h | h | h | h | h <;> simp [h]
        · have hle : 10 ^ k ≤ allDigit 1 n := by simpa using pow_mul_le_allDigit 1 n k hk
          by_cases he0 : e = 0
          · subst he0; rw [if_pos (by decide)]; omega
          · rw [if_neg (by simp [he0])]
            have he1 : 1 ≤ e := by omega
            have : (e - 1) * 10 ^ k + 10 ^ k = e * 10 ^ k := by
              calc (e - 1) * 10 ^ k + 10 ^ k = ((e - 1) + 1) * 10 ^ k := by ring
                _ = e * 10 ^ k := by rw [Nat.sub_add_cancel he1]
            omega
    · have hd2 : 2 ≤ d := by omega
      simp only [List.mem_append]; left
      have hal : allDigit d n = allDigit d (n - 1) + d * 10 ^ (n - 1) := by
        cases n with | zero => omega | succ m => simp [allDigit_succ_top]
      have h2d : 2 * 10 ^ (n - 1) ≤ d * 10 ^ (n - 1) := Nat.mul_le_mul_right _ hd2
      rcases hof with hEq | ⟨k, hk, e, he10, hed, hform⟩
      · rw [hal] at hEq
        omega
      · rw [hal] at hform
        have hk_eq : k = n - 1 := by
          by_contra hne
          have hkm : k < n - 1 := by omega
          have hsub : d * 10 ^ k ≤ allDigit d (n - 1) := pow_mul_le_allDigit d (n - 1) k hkm
          omega
        subst hk_eq
        have hqeq : q = allDigit d (n - 1) + e * 10 ^ (n - 1) := by omega
        have had_lt : allDigit d (n - 1) < 10 ^ (n - 1) := allDigit_le_pow d (n - 1) (by omega)
        have he1 : e = 1 := by
          rcases (by omega : e = 0 ∨ e = 1 ∨ 2 ≤ e) with rfl | rfl | he2
          · simp at hqeq; omega
          · rfl
          · nlinarith
        subst he1
        simp only [cand29, List.mem_map]
        refine ⟨d, ?_, by omega⟩
        rcases (by omega : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9) with
          h | h | h | h | h | h | h | h <;> simp [h]

def checkAllComposites (p : ℕ) : List ℕ → List ℕ → Bool
  | [], _ => true
  | q :: qs, ds =>
    if p ≤ q then checkAllComposites p qs ds
    else match ds with
      | [] => false
      | d :: ds' => decide (1 < d) && decide (d < q) && (q % d == 0) && checkAllComposites p qs ds'

lemma checkAllComposites_sound (p : ℕ) :
    ∀ qs ds : List ℕ, checkAllComposites p qs ds = true →
    ∀ q ∈ qs, q < p → ¬ q.Prime := by
  intro qs
  induction qs with
  | nil => intro _ _ q hq; simp at hq
  | cons x xs ih =>
    intro ds h q hq hqp hpq
    unfold checkAllComposites at h
    by_cases hpx : p ≤ x
    · rw [if_pos hpx] at h
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hxs
      · omega
      · exact ih ds h q hxs hqp hpq
    · rw [if_neg hpx] at h
      cases ds with
      | nil => contradiction
      | cons d ds' =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        rcases h with ⟨⟨⟨hd1, hdx⟩, hmod⟩, hrest⟩
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hxs
        · have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero hmod
          rcases hpq.eq_one_or_self_of_dvd d hdvd with h1 | hdx' <;> omega
        · exact ih ds' hrest q hxs hqp hpq

def checkRow (n p : ℕ) (divs : List ℕ) : Bool :=
  prattPrime p && decide (p < 2 * 10 ^ (n - 1)) &&
  ((Nat.digits 10 p).length == n) && decide (n - 1 ≤ (Nat.digits 10 p).count 1) &&
  checkAllComposites p (cand29 n ++ cand1 n) divs

lemma checkRow_sound (n p : ℕ) (divs : List ℕ) (hn : 2 ≤ n) (h : checkRow n p divs = true) :
    ∃ q : ℕ, IsLeast {r : ℕ | IsCandidate n r} q ∧ n - 1 ≤ (Nat.digits 10 q).count 1 := by
  unfold checkRow at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨hpPrime, hp2⟩, hlen⟩, hcnt⟩, hcomp⟩
  refine ⟨p, ⟨⟨prattPrime_sound p hpPrime, hlen, 1, hcnt⟩, ?_⟩, hcnt⟩
  intro r hr
  by_contra hlt
  have hrlt : r < p := by omega
  have hmem := cand_mem_of_lt hn hr hrlt hp2
  exact checkAllComposites_sound p (cand29 n ++ cand1 n) divs hcomp r hmem hrlt hr.1

private def r2 : ℕ × List ℕ := (11, [2])
private lemma ok2 : checkRow 2 r2.1 r2.2 = true := by decide +kernel
private def r3 : ℕ × List ℕ := (101, [])
private lemma ok3 : checkRow 3 r3.1 r3.2 = true := by decide +kernel
private def r4 : ℕ × List ℕ := (1117, [11, 2, 2, 3, 2, 5, 2, 3, 3])
private lemma ok4 : checkRow 4 r4.1 r4.2 = true := by decide +kernel
private def r5 : ℕ × List ℕ := (10111, [])
private lemma ok5 : checkRow 5 r5.1 r5.2 = true := by decide +kernel
private def r6 : ℕ × List ℕ := (101111, [])
private lemma ok6 : checkRow 6 r6.1 r6.2 = true := by decide +kernel
private def r7 : ℕ × List ℕ := (1111151, [239, 2, 2, 3, 2, 5, 2, 7, 2, 3, 3, 11, 3, 41, 3, 3, 3, 3])
private lemma ok7 : checkRow 7 r7.1 r7.2 = true := by decide +kernel
private def r8 : ℕ × List ℕ := (11110111, [7, 59, 29])
private lemma ok8 : checkRow 8 r8.1 r8.2 = true := by decide +kernel
private def r9 : ℕ × List ℕ := (101111111, [])
private lemma ok9 : checkRow 9 r9.1 r9.2 = true := by decide +kernel
private def r10 : ℕ × List ℕ := (1111111121, [11, 2, 2, 3, 2, 5, 2, 23, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3])
private lemma ok10 : checkRow 10 r10.1 r10.2 = true := by decide +kernel
private def r11 : ℕ × List ℕ := (11111111113, [21649, 2, 2, 23, 7, 19, 11, 41, 11, 211, 7, 101])
private lemma ok11 : checkRow 11 r11.1 r11.2 = true := by decide +kernel
private def r12 : ℕ × List ℕ := (101111111111, [])
private lemma ok12 : checkRow 12 r12.1 r12.2 = true := by decide +kernel
private def r13 : ℕ × List ℕ := (1111111118111, [53, 2, 2, 3, 2, 5, 2, 7, 2, 3, 3, 11, 3, 89417, 439, 3, 109, 23, 3, 3, 19, 3, 7, 29, 3, 491, 4373, 3, 3, 7, 3, 137, 73, 3, 1187, 3, 3, 3, 3, 3, 3, 3, 3])
private lemma ok13 : checkRow 13 r13.1 r13.2 = true := by decide +kernel
private def r14 : ℕ × List ℕ := (11111111111411, [11, 2, 2, 13, 2, 3, 2, 419, 2, 107, 139, 3, 17, 19, 3, 436819, 103, 3, 7, 6701, 3, 29, 17, 7, 5857, 127, 23, 67, 2851, 7, 166949, 5557])
private lemma ok14 : checkRow 14 r14.1 r14.2 = true := by decide +kernel
private def r15 : ℕ × List ℕ := (111111111116111, [3, 2, 2, 1163, 2, 5, 2, 3, 2, 7, 67, 11, 23, 3, 18503, 7, 3, 43, 17, 11, 3943, 179, 3, 7, 13, 3, 79, 47869, 7, 11, 67, 3, 29, 11, 101, 11, 17, 11, 7, 11, 29, 11, 101])
private lemma ok15 : checkRow 15 r15.1 r15.2 = true := by decide +kernel
private def r16 : ℕ × List ℕ := (1111111111111181, [11, 2, 2, 3, 2, 5, 2, 19, 2, 3, 3, 173, 3, 7, 41, 3, 157, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3])
private lemma ok16 : checkRow 16 r16.1 r16.2 = true := by decide +kernel
private def r17 : ℕ × List ℕ := (11111111101111111, [7, 1697, 11, 12527, 11, 479, 7, 10973])
private lemma ok17 : checkRow 17 r17.1 r17.2 = true := by decide +kernel
private def r18 : ℕ × List ℕ := (101111111111111111, [])
private lemma ok18 : checkRow 18 r18.1 r18.2 = true := by decide +kernel
private def r19 : ℕ × List ℕ := (1111111111111111111, [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3])
private lemma ok19 : checkRow 19 r19.1 r19.2 = true := by decide +kernel
private def r20 : ℕ × List ℕ := (11011111111111111111, [67])
private lemma ok20 : checkRow 20 r20.1 r20.2 = true := by decide +kernel
private def r21 : ℕ × List ℕ := (111111111111111119111, [3, 2, 2, 29, 2, 5, 2, 3, 2, 7, 17, 11, 719, 3, 41, 7, 3, 167, 229, 11, 89, 11497, 3, 7, 13, 3, 12853, 47, 7, 11, 59, 3, 73, 19, 3, 13, 11, 41, 11, 41269, 11, 7, 11, 9949, 11, 523, 11, 7, 11, 17, 11, 199])
private lemma ok21 : checkRow 21 r21.1 r21.2 = true := by decide +kernel
private def r22 : ℕ × List ℕ := (1111111111111111111511, [11, 2, 2, 3, 2, 5, 2, 179, 2, 3, 3, 19, 3, 7, 39541, 3, 3049883, 4243, 3, 3, 7, 3, 43, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3])
private lemma ok22 : checkRow 22 r22.1 r22.2 = true := by decide +kernel
private def r23 : ℕ × List ℕ := (11111111111111111111111, [2, 101, 7, 29, 11, 61, 11, 19, 7, 101, 11, 73, 11, 101, 7, 263068073, 11, 47, 11, 73, 7, 101])
private lemma ok23 : checkRow 23 r23.1 r23.2 = true := by decide +kernel
private def r24 : ℕ × List ℕ := (111011111111111111111111, [83, 487])
private lemma ok24 : checkRow 24 r24.1 r24.2 = true := by decide +kernel
private def r25 : ℕ × List ℕ := (1111111111111111111118111, [41, 2, 2, 3, 2, 5, 2, 7, 2, 3, 3, 11, 3, 709, 751, 3, 490263199889, 1093, 3, 3, 47, 3, 7, 227, 3, 17, 2441, 3, 3, 7, 3, 167, 17, 3, 1759, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3])
private lemma ok25 : checkRow 25 r25.1 r25.2 = true := by decide +kernel
private def r26 : ℕ × List ℕ := (11111111111101111111111111, [61, 41, 7, 503, 103, 157, 41, 23, 7, 277, 241])
private lemma ok26 : checkRow 26 r26.1 r26.2 = true := by decide +kernel
private def r27 : ℕ × List ℕ := (111111111111111111111111191, [3, 2, 2, 1297561, 2, 5, 2, 3, 2, 7, 101, 11, 2732475085597, 3, 1049, 7, 3, 184321, 11, 7, 11, 101, 11, 83, 11, 7, 11, 47, 11, 29, 11, 7, 11, 101, 11, 15348419, 11, 7, 11, 26453182057, 11, 101])
private lemma ok27 : checkRow 27 r27.1 r27.2 = true := by decide +kernel
private def r28 : ℕ × List ℕ := (1111111111111111111111111511, [11, 2, 2, 3, 2, 5, 2, 31, 2, 3, 3, 17, 3, 7, 5107, 3, 55441, 241, 3, 3, 7, 3, 277, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3])
private lemma ok28 : checkRow 28 r28.1 r28.2 = true := by decide +kernel
private def r29 : ℕ × List ℕ := (11111111111111111111111011111, [11, 127, 7, 1487, 11, 17, 11, 259823, 7, 3187, 11, 71, 11, 43, 7, 19, 11, 30559, 11, 83, 7, 17])
private lemma ok29 : checkRow 29 r29.1 r29.2 = true := by decide +kernel
private def r30 : ℕ × List ℕ := (111110111111111111111111111111, [933781129, 23, 12551043404681, 131])
private lemma ok30 : checkRow 30 r30.1 r30.2 = true := by decide +kernel

end A241100H1

open A241100H1 in
theorem OMA.solution : OMA.R_oeis_a241100_R1_H1_R1.H1 := by
  intro n hn1 hn30
  by_cases h1 : n = 1
  · subst h1; exact ⟨2, ⟨⟨by decide, by decide, 2, by decide⟩, fun q hq => hq.1.two_le⟩, by decide⟩
  by_cases h2 : n = 2
  · subst h2; exact checkRow_sound 2 r2.1 r2.2 (by decide) ok2
  by_cases h3 : n = 3
  · subst h3; exact checkRow_sound 3 r3.1 r3.2 (by decide) ok3
  by_cases h4 : n = 4
  · subst h4; exact checkRow_sound 4 r4.1 r4.2 (by decide) ok4
  by_cases h5 : n = 5
  · subst h5; exact checkRow_sound 5 r5.1 r5.2 (by decide) ok5
  by_cases h6 : n = 6
  · subst h6; exact checkRow_sound 6 r6.1 r6.2 (by decide) ok6
  by_cases h7 : n = 7
  · subst h7; exact checkRow_sound 7 r7.1 r7.2 (by decide) ok7
  by_cases h8 : n = 8
  · subst h8; exact checkRow_sound 8 r8.1 r8.2 (by decide) ok8
  by_cases h9 : n = 9
  · subst h9; exact checkRow_sound 9 r9.1 r9.2 (by decide) ok9
  by_cases h10 : n = 10
  · subst h10; exact checkRow_sound 10 r10.1 r10.2 (by decide) ok10
  by_cases h11 : n = 11
  · subst h11; exact checkRow_sound 11 r11.1 r11.2 (by decide) ok11
  by_cases h12 : n = 12
  · subst h12; exact checkRow_sound 12 r12.1 r12.2 (by decide) ok12
  by_cases h13 : n = 13
  · subst h13; exact checkRow_sound 13 r13.1 r13.2 (by decide) ok13
  by_cases h14 : n = 14
  · subst h14; exact checkRow_sound 14 r14.1 r14.2 (by decide) ok14
  by_cases h15 : n = 15
  · subst h15; exact checkRow_sound 15 r15.1 r15.2 (by decide) ok15
  by_cases h16 : n = 16
  · subst h16; exact checkRow_sound 16 r16.1 r16.2 (by decide) ok16
  by_cases h17 : n = 17
  · subst h17; exact checkRow_sound 17 r17.1 r17.2 (by decide) ok17
  by_cases h18 : n = 18
  · subst h18; exact checkRow_sound 18 r18.1 r18.2 (by decide) ok18
  by_cases h19 : n = 19
  · subst h19; exact checkRow_sound 19 r19.1 r19.2 (by decide) ok19
  by_cases h20 : n = 20
  · subst h20; exact checkRow_sound 20 r20.1 r20.2 (by decide) ok20
  by_cases h21 : n = 21
  · subst h21; exact checkRow_sound 21 r21.1 r21.2 (by decide) ok21
  by_cases h22 : n = 22
  · subst h22; exact checkRow_sound 22 r22.1 r22.2 (by decide) ok22
  by_cases h23 : n = 23
  · subst h23; exact checkRow_sound 23 r23.1 r23.2 (by decide) ok23
  by_cases h24 : n = 24
  · subst h24; exact checkRow_sound 24 r24.1 r24.2 (by decide) ok24
  by_cases h25 : n = 25
  · subst h25; exact checkRow_sound 25 r25.1 r25.2 (by decide) ok25
  by_cases h26 : n = 26
  · subst h26; exact checkRow_sound 26 r26.1 r26.2 (by decide) ok26
  by_cases h27 : n = 27
  · subst h27; exact checkRow_sound 27 r27.1 r27.2 (by decide) ok27
  by_cases h28 : n = 28
  · subst h28; exact checkRow_sound 28 r28.1 r28.2 (by decide) ok28
  by_cases h29 : n = 29
  · subst h29; exact checkRow_sound 29 r29.1 r29.2 (by decide) ok29
  have h30 : n = 30 := by omega
  subst h30; exact checkRow_sound 30 r30.1 r30.2 (by decide) ok30
