import OMAStatements.S_mo_433548

namespace OMA.S_mo_433548.Proof

open OMA.S_mo_433548

/-!
## Section 1: Ordered-Field Helpers and Archimedes Polygon Geometry
-/

section Archimedes

variable {F : Type*} [Field F] [LinearOrder F] [IsOrderedRing F]

private lemma two_pos' : (0 : F) < 2 := by
  have h1 : (0 : F) < 1 := zero_lt_one
  have h : (0 : F) + 0 < 1 + 1 := add_lt_add h1 h1
  rw [add_zero, one_add_one_eq_two] at h
  exact h

private lemma two_ne_zero' : (2 : F) ≠ 0 := ne_of_gt two_pos'

private lemma four_eq : (4 : F) = 2 * 2 := by
  calc (4 : F) = ((2 * 2 : ℕ) : F) := by norm_cast
    _ = 2 * 2 := by rw [Nat.cast_mul, Nat.cast_ofNat]

private lemma four_pos' : (0 : F) < 4 := by
  rw [four_eq]; exact mul_pos two_pos' two_pos'

private lemma four_ne_zero' : (4 : F) ≠ 0 := ne_of_gt four_pos'

private lemma eight_eq : (8 : F) = 4 * 2 := by
  calc (8 : F) = ((4 * 2 : ℕ) : F) := by norm_cast
    _ = 4 * 2 := by rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]

private lemma eight_pos' : (0 : F) < 8 := by
  rw [eight_eq]; exact mul_pos four_pos' two_pos'

private lemma pow_two_pos (n : ℕ) : (0 : F) < (2 : F) ^ n := pow_pos two_pos' n

private lemma pow_four_pos (n : ℕ) : (0 : F) < (4 : F) ^ n := pow_pos four_pos' n

private lemma sq_eq_sq_of_pos {x y : F} (hx : 0 < x) (hy : 0 < y) (h : x * x = y * y) :
    x = y := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exfalso
    have h1 : x * x < y * y := mul_lt_mul'' hlt hlt (le_of_lt hx) (le_of_lt hx)
    exact ne_of_lt h1 h
  · exact heq
  · exfalso
    have h1 : y * y < x * x := mul_lt_mul'' hgt hgt (le_of_lt hy) (le_of_lt hy)
    exact ne_of_lt h1 h.symm

private lemma pos_sqrt_of_euclidean (heuc : IsEuclideanField F) {x : F} (hx : 0 < x) :
    ∃ y : F, 0 < y ∧ y * y = x := by
  obtain ⟨y, hy⟩ := heuc x hx
  rcases lt_trichotomy y 0 with hlt | heq | hgt
  · refine ⟨-y, neg_pos.mpr hlt, ?_⟩
    rw [neg_mul_neg]; exact hy
  · exfalso; rw [heq, zero_mul] at hy; exact ne_of_gt hx hy.symm
  · exact ⟨y, hgt, hy⟩

private lemma nat_lt_two_pow : ∀ n : ℕ, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := nat_lt_two_pow n
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    rw [Nat.pow_succ, Nat.mul_two]
    omega

omit [LinearOrder F] [IsOrderedRing F] in
private lemma nat_cast_pow_two (n : ℕ) : ((2 ^ n : ℕ) : F) = (2 : F) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ, Nat.cast_mul, ih, pow_succ, Nat.cast_ofNat]

omit [LinearOrder F] [IsOrderedRing F] in
private lemma nat_cast_pow_four (n : ℕ) : ((4 ^ n : ℕ) : F) = (4 : F) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ, Nat.cast_mul, ih, pow_succ, Nat.cast_ofNat]

private lemma archimedesPair_props {n : ℕ} {c s : F} (h : ArchimedesPair n c s) :
    c * c + s * s = 1 ∧ 0 ≤ c ∧ 0 < s ∧ (1 ≤ n → 0 < c ∧ c < 1) := by
  induction n generalizing c s with
  | zero =>
    rcases h with ⟨hc, hs⟩
    subst hc; subst hs
    refine ⟨by simp, le_refl 0, zero_lt_one, fun h1 => absurd h1 (by decide)⟩
  | succ k ih =>
    rcases h with ⟨c', s', h', hc, hs, hcsq, hssq⟩
    obtain ⟨hunit', hc0', hs0', _⟩ := ih h'
    have hunit : c * c + s * s = 1 := by
      rw [hcsq, hssq, ← add_div]
      have hnum : (1 + c') + (1 - c') = (2 : F) := by
        rw [sub_eq_add_neg, add_assoc, add_left_comm c' 1, add_neg_cancel, add_zero, one_add_one_eq_two]
      rw [hnum, div_self two_ne_zero']
    have hc_lt1 : c < 1 := by
      have hc_sq_lt1 : c * c < 1 * 1 := by
        rw [one_mul]
        have hs_sq_pos : 0 < s * s := mul_pos hs hs
        have : c * c < c * c + s * s := lt_add_of_pos_right (c * c) hs_sq_pos
        rwa [hunit] at this
      by_contra hge
      push Not at hge
      have hge_sq : 1 * 1 ≤ c * c := mul_le_mul hge hge zero_le_one (le_of_lt hc)
      exact not_lt_of_ge hge_sq hc_sq_lt1
    exact ⟨hunit, le_of_lt hc, hs, fun _ => ⟨hc, hc_lt1⟩⟩

private lemma archimedesPair_unique {n : ℕ} {c1 s1 c2 s2 : F}
    (h1 : ArchimedesPair n c1 s1) (h2 : ArchimedesPair n c2 s2) :
    c1 = c2 ∧ s1 = s2 := by
  induction n generalizing c1 s1 c2 s2 with
  | zero =>
    rcases h1 with ⟨hc1, hs1⟩
    rcases h2 with ⟨hc2, hs2⟩
    exact ⟨hc1.trans hc2.symm, hs1.trans hs2.symm⟩
  | succ k ih =>
    rcases h1 with ⟨c1', s1', hp1, hc1, hs1, hcsq1, hssq1⟩
    rcases h2 with ⟨c2', s2', hp2, hc2, hs2, hcsq2, hssq2⟩
    obtain ⟨hce, _⟩ := ih hp1 hp2
    subst hce
    exact ⟨sq_eq_sq_of_pos hc1 hc2 (hcsq1.trans hcsq2.symm),
           sq_eq_sq_of_pos hs1 hs2 (hssq1.trans hssq2.symm)⟩

private lemma archimedesPair_exists (heuc : IsEuclideanField F) :
    ∀ n : ℕ, ∃ c s : F, ArchimedesPair n c s
  | 0 => ⟨0, 1, rfl, rfl⟩
  | n + 1 => by
    obtain ⟨c', s', h'⟩ := archimedesPair_exists heuc n
    obtain ⟨hunit', hc0', hs0', _⟩ := archimedesPair_props h'
    have h1pc : 0 < (1 + c') / 2 :=
      div_pos (add_pos_of_pos_of_nonneg zero_lt_one hc0') two_pos'
    have hc_lt1 : c' < 1 := by
      have hc_sq : c' * c' < 1 * 1 := by
        rw [one_mul]
        have : c' * c' < c' * c' + s' * s' := lt_add_of_pos_right _ (mul_pos hs0' hs0')
        rwa [hunit'] at this
      by_contra hge
      push Not at hge
      exact not_lt_of_ge (mul_le_mul hge hge zero_le_one hc0') hc_sq
    have h1mc : 0 < (1 - c') / 2 := div_pos (sub_pos.mpr hc_lt1) two_pos'
    obtain ⟨c, hc, hcsq⟩ := pos_sqrt_of_euclidean heuc h1pc
    obtain ⟨s, hs, hssq⟩ := pos_sqrt_of_euclidean heuc h1mc
    exact ⟨c, s, c', s', h', hc, hs, hcsq, hssq⟩

private lemma archimedes_double_angle {n : ℕ} {c s c' s' : F}
    (h : ArchimedesPair n c s) (h' : ArchimedesPair (n + 1) c' s') :
    2 * s' * c' = s := by
  rcases h' with ⟨c0, s0, hp0, hc', hs', hcsq, hssq⟩
  rcases archimedesPair_unique h hp0 with ⟨rfl, rfl⟩
  obtain ⟨hunit, _, hs, _⟩ := archimedesPair_props h
  have hpos : 0 < 2 * s' * c' := mul_pos (mul_pos two_pos' hs') hc'
  apply sq_eq_sq_of_pos hpos hs
  have hsq : (2 * s' * c') * (2 * s' * c') = (2 * 2) * (s' * s') * (c' * c') := by
    simp only [mul_assoc, mul_left_comm, mul_comm]
  rw [hsq, hssq, hcsq]
  have hprod : (2 * 2) * ((1 - c) / 2) * ((1 + c) / 2) = (1 - c) * (1 + c) := by
    rw [mul_assoc (2 * 2), div_mul_div_comm, ← mul_div_assoc, mul_comm (2 * 2),
        mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero' two_ne_zero')]
  rw [hprod]
  have hdiff : (1 - c) * (1 + c) = 1 - c * c := by
    rw [sub_mul, one_mul, mul_add, mul_one, sub_eq_add_neg, neg_add,
        add_assoc, add_neg_cancel_left, ← sub_eq_add_neg]
  rw [hdiff]
  exact (eq_sub_of_add_eq' hunit).symm

private lemma archimedes_s_sq_step {n : ℕ} {c s c' s' : F}
    (h : ArchimedesPair n c s) (h' : ArchimedesPair (n + 1) c' s') :
    s' * s' = (s * s) / (2 * (1 + c)) := by
  rcases h' with ⟨c0, s0, hp0, _, _, _, hssq⟩
  rcases archimedesPair_unique h hp0 with ⟨rfl, rfl⟩
  obtain ⟨hunit, hc0', _, _⟩ := archimedesPair_props h
  have h1pc_pos : 0 < 1 + c := add_pos_of_pos_of_nonneg zero_lt_one hc0'
  have h1pc_ne : 1 + c ≠ 0 := ne_of_gt h1pc_pos
  rw [hssq]
  have hs_sq : s * s = (1 - c) * (1 + c) := by
    have h1 : (1 - c) * (1 + c) = 1 - c * c := by
      rw [sub_mul, one_mul, mul_add, mul_one, sub_eq_add_neg, neg_add,
          add_assoc, add_neg_cancel_left, ← sub_eq_add_neg]
    rw [h1]
    exact eq_sub_of_add_eq' hunit
  rw [hs_sq, mul_div_mul_right _ _ h1pc_ne]

private lemma archimedes_s_sq_bounds :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {c s : F}, ArchimedesPair n c s →
      (1 : F) / (4 : F) ^ n < s * s ∧ s * s ≤ (1 : F) / (2 : F) ^ n
  | 0, h1, _, _, _ => absurd h1 (by decide)
  | 1, _, c, s, h => by
    rcases h with ⟨c0, s0, ⟨hc0, _⟩, _, _, _, hssq⟩
    subst hc0
    rw [sub_zero] at hssq; rw [pow_one, pow_one]
    rw [hssq]
    refine ⟨?_, le_refl _⟩
    have h2lt4 : (2 : F) < 4 := by
      rw [four_eq]; exact lt_mul_of_one_lt_right two_pos' one_lt_two
    exact (div_lt_div_iff₀ four_pos' two_pos').mpr (by rw [one_mul, one_mul]; exact h2lt4)
  | k + 2, _, c, s, h => by
    rcases h with ⟨c', s', hp', hc, hs, hcsq, hssq⟩
    have hstep := archimedes_s_sq_step hp' ⟨c', s', hp', hc, hs, hcsq, hssq⟩
    obtain ⟨hlo, hhi⟩ := archimedes_s_sq_bounds (Nat.succ_le_succ (Nat.zero_le k)) hp'
    obtain ⟨_, _, _, h1k⟩ := archimedesPair_props hp'
    obtain ⟨hc'_pos, hc'_lt1⟩ := h1k (Nat.succ_le_succ (Nat.zero_le k))
    have hdenom_gt2 : (2 : F) < 2 * (1 + c') := by
      have : (1 : F) < 1 + c' := lt_add_of_pos_right 1 hc'_pos
      simpa [mul_one] using mul_lt_mul_of_pos_left this two_pos'
    have hdenom_lt4 : 2 * (1 + c') < 4 := by
      rw [four_eq]
      have : 1 + c' < (2 : F) := by
        rw [← one_add_one_eq_two]; exact add_lt_add_of_le_of_lt (le_refl 1) hc'_lt1
      exact mul_lt_mul_of_pos_left this two_pos'
    have hdenom_pos : 0 < 2 * (1 + c') := lt_trans two_pos' hdenom_gt2
    rw [hstep]
    constructor
    · calc (1 : F) / (4 : F) ^ (k + 2)
          = ((1 : F) / (4 : F) ^ (k + 1)) / 4 := by rw [pow_succ, div_div]
        _ < (s' * s') / 4 := div_lt_div_of_pos_right hlo four_pos'
        _ < (s' * s') / (2 * (1 + c')) :=
            div_lt_div_of_pos_left (mul_pos (archimedesPair_props hp').2.2.1 (archimedesPair_props hp').2.2.1)
              hdenom_pos hdenom_lt4
    · calc (s' * s') / (2 * (1 + c'))
          ≤ (s' * s') / 2 :=
            le_of_lt (div_lt_div_of_pos_left
              (mul_pos (archimedesPair_props hp').2.2.1 (archimedesPair_props hp').2.2.1)
              two_pos' hdenom_gt2)
        _ ≤ ((1 : F) / (2 : F) ^ (k + 1)) / 2 := div_le_div_of_nonneg_right hhi (le_of_lt two_pos')
        _ = (1 : F) / (2 : F) ^ (k + 2) := by rw [div_div, ← pow_succ]

private lemma archimedes_n1_values {c s : F} (h : ArchimedesPair 1 c s) :
    c = s ∧ c * c = 1 / 2 ∧ s * s = 1 / 2 := by
  rcases h with ⟨c0, s0, ⟨hc0, _⟩, hc, hs, hcsq, hssq⟩
  subst hc0
  rw [add_zero] at hcsq
  rw [sub_zero] at hssq
  exact ⟨sq_eq_sq_of_pos hc hs (hcsq.trans hssq.symm), hcsq, hssq⟩

private lemma inscribed_strict_step {n : ℕ} {c1 s1 c2 s2 : F}
    (h1 : ArchimedesPair n c1 s1) (h2 : ArchimedesPair (n + 1) c2 s2) :
    (2 : F) ^ (n + 2) * s1 < (2 : F) ^ (n + 3) * s2 := by
  have hda := archimedes_double_angle h1 h2
  obtain ⟨_, _, hs2, h2p⟩ := archimedesPair_props h2
  obtain ⟨_, hc2_lt1⟩ := h2p (Nat.succ_le_succ (Nat.zero_le n))
  have hlt : s1 < 2 * s2 := by
    rw [← hda]
    have := mul_lt_mul_of_pos_left hc2_lt1 (mul_pos two_pos' hs2)
    rwa [mul_one] at this
  calc (2 : F) ^ (n + 2) * s1
      < (2 : F) ^ (n + 2) * (2 * s2) := mul_lt_mul_of_pos_left hlt (pow_two_pos (n + 2))
    _ = (2 : F) ^ (n + 3) * s2 := by rw [← mul_assoc, ← pow_succ]

private lemma circumscribed_strict_step {n : ℕ} (hn : 1 ≤ n) {c1 s1 c2 s2 : F}
    (h1 : ArchimedesPair n c1 s1) (h2 : ArchimedesPair (n + 1) c2 s2) :
    (2 : F) ^ (n + 3) * (s2 / c2) < (2 : F) ^ (n + 2) * (s1 / c1) := by
  have hda := archimedes_double_angle h1 h2
  obtain ⟨_, _, hs1, h1p⟩ := archimedesPair_props h1
  obtain ⟨hc1_pos, hc1_lt1⟩ := h1p hn
  obtain ⟨_, _, _, h2p⟩ := archimedesPair_props h2
  obtain ⟨hc2_pos, _⟩ := h2p (Nat.succ_le_succ (Nat.zero_le n))
  rcases h2 with ⟨c0, s0, hp0, _, _, hcsq2, _⟩
  rcases archimedesPair_unique h1 hp0 with ⟨rfl, rfl⟩
  have heq : (2 : F) ^ (n + 3) * (s2 / c2) = (2 : F) ^ (n + 2) * (s1 / ((1 + c1) / 2)) := by
    have hfrac : 2 * (s2 / c2) = s1 / (c2 * c2) := by
      rw [← hda]
      have hne : c2 ≠ 0 := ne_of_gt hc2_pos
      rw [mul_div_assoc', mul_div_mul_right _ _ hne]
    rw [show n + 3 = (n + 2) + 1 by rfl, pow_succ, mul_assoc, hfrac, hcsq2]
  rw [heq]
  apply mul_lt_mul_of_pos_left _ (pow_two_pos (n + 2))
  have hc1_lt_mid : c1 < (1 + c1) / 2 := by
    apply (lt_div_iff₀ two_pos').mpr
    rw [mul_two]
    exact add_lt_add_left hc1_lt1 c1
  exact div_lt_div_of_pos_left hs1 hc1_pos hc1_lt_mid

private lemma inscribed_mono_le (heuc : IsEuclideanField F) {m n : ℕ} (_hm : 1 ≤ m) (hmn : m ≤ n)
    {cm sm cn sn : F} (hpm : ArchimedesPair m cm sm) (hpn : ArchimedesPair n cn sn) :
    (2 : F) ^ (m + 2) * sm ≤ (2 : F) ^ (n + 2) * sn := by
  induction hmn generalizing cn sn with
  | refl =>
    obtain ⟨_, hse⟩ := archimedesPair_unique hpm hpn
    rw [hse]
  | @step k hmk ih =>
    obtain ⟨ck, sk, hpk⟩ := archimedesPair_exists heuc k
    exact le_trans (ih hpk) (le_of_lt (inscribed_strict_step hpk hpn))

private lemma circumscribed_anti_le (heuc : IsEuclideanField F) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {cm sm cn sn : F} (hpm : ArchimedesPair m cm sm) (hpn : ArchimedesPair n cn sn) :
    (2 : F) ^ (n + 2) * (sn / cn) ≤ (2 : F) ^ (m + 2) * (sm / cm) := by
  induction hmn generalizing cn sn with
  | refl =>
    obtain ⟨hce, hse⟩ := archimedesPair_unique hpm hpn
    rw [hce, hse]
  | @step k hmk ih =>
    obtain ⟨ck, sk, hpk⟩ := archimedesPair_exists heuc k
    exact le_trans (le_of_lt (circumscribed_strict_step (le_trans hm hmk) hpk hpn)) (ih hpk)

private lemma inscribed_gt_four (heuc : IsEuclideanField F) {n : ℕ} (hn : 1 ≤ n)
    {c s : F} (hp : ArchimedesPair n c s) :
    (4 : F) < (2 : F) ^ (n + 2) * s := by
  obtain ⟨c1, s1, hp1⟩ := archimedesPair_exists heuc 1
  have hle := inscribed_mono_le heuc (le_refl 1) hn hp1 hp
  refine lt_of_lt_of_le ?_ hle
  obtain ⟨_, _, hs1_sq⟩ := archimedes_n1_values hp1
  have hs1_pos : 0 < s1 := (archimedesPair_props hp1).2.2.1
  have h8 : (2 : F) ^ (1 + 2) = 8 := by
    rw [show 1 + 2 = 3 by rfl, pow_succ, pow_succ, pow_one, ← four_eq, ← eight_eq]
  rw [h8]
  have hsq : (4 : F) * 4 < (8 * s1) * (8 * s1) := by
    have hl : (8 * s1) * (8 * s1) = 8 * 8 * (s1 * s1) := by
      simp only [mul_assoc, mul_left_comm, mul_comm]
    rw [hl, hs1_sq, eight_eq]
    have h42 : (4 * 2) * (4 * 2) * (1 / 2) = (4 : F) * 4 * 2 := by
      rw [mul_one_div, ← mul_assoc (4 * 2) 4 2, mul_div_cancel_right₀ _ two_ne_zero']
      simp only [mul_left_comm, mul_comm]
    rw [h42]
    exact lt_mul_of_one_lt_right (mul_pos four_pos' four_pos') one_lt_two
  by_contra hge
  push Not at hge
  have := mul_le_mul hge hge (le_of_lt (mul_pos eight_pos' hs1_pos)) (le_of_lt four_pos')
  exact not_lt_of_ge this hsq

private lemma circumscribed_le_eight (heuc : IsEuclideanField F) {n : ℕ} (hn : 1 ≤ n)
    {c s : F} (hp : ArchimedesPair n c s) :
    (2 : F) ^ (n + 2) * (s / c) ≤ 8 := by
  obtain ⟨c1, s1, hp1⟩ := archimedesPair_exists heuc 1
  have hle := circumscribed_anti_le heuc (le_refl 1) hn hp1 hp
  refine le_trans hle ?_
  obtain ⟨hcs1, _, _⟩ := archimedes_n1_values hp1
  have hc1_ne : c1 ≠ 0 := ne_of_gt ((archimedesPair_props hp1).2.2.2 (le_refl 1)).1
  have h8 : (2 : F) ^ (1 + 2) = 8 := by
    rw [show 1 + 2 = 3 by rfl, pow_succ, pow_succ, pow_one, ← four_eq, ← eight_eq]
  rw [h8, hcs1, div_self (by rwa [← hcs1]), mul_one]

private lemma inscribed_lt_circumscribed_same {n : ℕ} (hn : 1 ≤ n)
    {c s : F} (hp : ArchimedesPair n c s) :
    (2 : F) ^ (n + 2) * s < (2 : F) ^ (n + 2) * (s / c) := by
  obtain ⟨_, _, hs, h1⟩ := archimedesPair_props hp
  obtain ⟨hc_pos, hc_lt1⟩ := h1 hn
  apply mul_lt_mul_of_pos_left _ (pow_two_pos (n + 2))
  exact (lt_div_iff₀ hc_pos).mpr (by simpa [mul_one] using mul_lt_mul_of_pos_left hc_lt1 hs)

private lemma inscribed_lt_circumscribed_all (heuc : IsEuclideanField F)
    {a b : F} (ha : InInscribedSet a) (hb : InCircumscribedSet b) : a < b := by
  rcases ha with ⟨m, hm, cm, sm, hpm, rfl⟩
  rcases hb with ⟨n, hn, cn, sn, hpn, rfl⟩
  let k := max m n
  have hmk : m ≤ k := le_max_left m n
  have hnk : n ≤ k := le_max_right m n
  have hk1 : 1 ≤ k := le_trans hm hmk
  obtain ⟨ck, sk, hpk⟩ := archimedesPair_exists heuc k
  calc (2 : F) ^ (m + 2) * sm
      ≤ (2 : F) ^ (k + 2) * sk := inscribed_mono_le heuc hm hmk hpm hpk
    _ < (2 : F) ^ (k + 2) * (sk / ck) := inscribed_lt_circumscribed_same hk1 hpk
    _ ≤ (2 : F) ^ (n + 2) * (sn / cn) := circumscribed_anti_le heuc hn hnk hpn hpk

private lemma inscribed_step_lower_bound (heuc : IsEuclideanField F)
    {n : ℕ} (_hn : 1 ≤ n) {c1 s1 c2 s2 : F}
    (h1 : ArchimedesPair n c1 s1) (h2 : ArchimedesPair (n + 1) c2 s2) :
    (1 : F) / (4 : F) ^ (n + 1) < (2 : F) ^ (n + 3) * s2 - (2 : F) ^ (n + 2) * s1 := by
  have hda := archimedes_double_angle h1 h2
  obtain ⟨hunit2, _, hs2, h2p⟩ := archimedesPair_props h2
  obtain ⟨hc2_pos, hc2_lt1⟩ := h2p (Nat.succ_le_succ (Nat.zero_le n))
  have h1pc2_pos : 0 < 1 + c2 := add_pos zero_lt_one hc2_pos
  have h1pc2_lt2 : 1 + c2 < 2 := by
    rw [← one_add_one_eq_two]; exact add_lt_add_of_le_of_lt (le_refl 1) hc2_lt1
  have hdiff_id : (2 : F) ^ (n + 3) * s2 - (2 : F) ^ (n + 2) * s1 =
      ((2 : F) ^ (n + 3) * s2) * ((s2 * s2) / (1 + c2)) := by
    have h1mc2 : 1 - c2 = (s2 * s2) / (1 + c2) := by
      apply eq_div_of_mul_eq (ne_of_gt h1pc2_pos)
      have : (1 - c2) * (1 + c2) = 1 - c2 * c2 := by
        rw [sub_mul, one_mul, mul_add, mul_one, sub_eq_add_neg, neg_add,
            add_assoc, add_neg_cancel_left, ← sub_eq_add_neg]
      rw [this]
      exact (eq_sub_of_add_eq' hunit2).symm
    rw [← h1mc2, mul_sub, mul_one, ← hda, show n + 3 = (n + 2) + 1 by rfl, pow_succ]
    simp only [mul_assoc, mul_comm]
  rw [hdiff_id]
  have hA2_gt4 : (4 : F) < (2 : F) ^ (n + 3) * s2 :=
    inscribed_gt_four heuc (Nat.succ_le_succ (Nat.zero_le n)) h2
  have hs2_sq_pos : 0 < s2 * s2 := mul_pos hs2 hs2
  have hfrac_gt : (s2 * s2) / 2 < (s2 * s2) / (1 + c2) :=
    div_lt_div_of_pos_left hs2_sq_pos h1pc2_pos h1pc2_lt2
  have hs2_lb : (1 : F) / (4 : F) ^ (n + 1) < s2 * s2 :=
    (archimedes_s_sq_bounds (Nat.succ_le_succ (Nat.zero_le n)) h2).1
  calc (1 : F) / (4 : F) ^ (n + 1)
      < s2 * s2 := hs2_lb
    _ < 2 * (s2 * s2) := lt_mul_of_one_lt_left hs2_sq_pos one_lt_two
    _ = 4 * ((s2 * s2) / 2) := by
        rw [four_eq, mul_assoc, mul_div_cancel₀ _ two_ne_zero']
    _ < ((2 : F) ^ (n + 3) * s2) * ((s2 * s2) / (1 + c2)) :=
        mul_lt_mul'' hA2_gt4 hfrac_gt (le_of_lt four_pos') (le_of_lt (div_pos hs2_sq_pos two_pos'))

private lemma circumscribed_step_lower_bound (heuc : IsEuclideanField F)
    {n : ℕ} (hn : 1 ≤ n) {c1 s1 c2 s2 : F}
    (h1 : ArchimedesPair n c1 s1) (h2 : ArchimedesPair (n + 1) c2 s2) :
    (1 : F) / (4 : F) ^ n < (2 : F) ^ (n + 2) * (s1 / c1) - (2 : F) ^ (n + 3) * (s2 / c2) := by
  have hda := archimedes_double_angle h1 h2
  obtain ⟨hunit1, _, hs1, h1p⟩ := archimedesPair_props h1
  obtain ⟨hc1_pos, hc1_lt1⟩ := h1p hn
  obtain ⟨_, _, _, h2p⟩ := archimedesPair_props h2
  obtain ⟨hc2_pos, _⟩ := h2p (Nat.succ_le_succ (Nat.zero_le n))
  rcases h2 with ⟨c0, s0, hp0, _, _, hcsq2, _⟩
  rcases archimedesPair_unique h1 hp0 with ⟨rfl, rfl⟩
  have h1pc1_pos : 0 < 1 + c1 := add_pos zero_lt_one hc1_pos
  have h1pc1_ne : 1 + c1 ≠ 0 := ne_of_gt h1pc1_pos
  have h1pc1_lt2 : 1 + c1 < 2 := by
    rw [← one_add_one_eq_two]; exact add_lt_add_of_le_of_lt (le_refl 1) hc1_lt1
  have hB2_eq : (2 : F) ^ (n + 3) * (s2 / c2) =
      ((2 : F) ^ (n + 2) * (s1 / c1)) * (2 * c1 / (1 + c1)) := by
    have hfrac : 2 * (s2 / c2) = s1 / ((1 + c1) / 2) := by
      rw [← hda, ← hcsq2, mul_div_assoc', mul_div_mul_right _ _ (ne_of_gt hc2_pos)]
    rw [show n + 3 = (n + 2) + 1 by rfl, pow_succ, mul_assoc, hfrac]
    have hne1 : c1 ≠ 0 := ne_of_gt hc1_pos
    rw [mul_assoc, div_mul_div_comm, div_div_eq_mul_div]
    congr 1
    rw [mul_comm s1 2, ← mul_div_mul_left (2 * s1) (1 + c1) hne1]
    congr 1; simp only [mul_left_comm, mul_comm]
  have hdiff_id : (2 : F) ^ (n + 2) * (s1 / c1) - (2 : F) ^ (n + 3) * (s2 / c2) =
      ((2 : F) ^ (n + 2) * (s1 / c1)) * ((s1 * s1) / ((1 + c1) * (1 + c1))) := by
    rw [hB2_eq]
    have hfac : 1 - 2 * c1 / (1 + c1) = (s1 * s1) / ((1 + c1) * (1 + c1)) := by
      have h1 : 1 - 2 * c1 / (1 + c1) = (1 - c1) / (1 + c1) := by
        calc 1 - 2 * c1 / (1 + c1) = (1 + c1) / (1 + c1) - 2 * c1 / (1 + c1) := by
              rw [div_self h1pc1_ne]
          _ = ((1 + c1) - 2 * c1) / (1 + c1) := (sub_div _ _ _).symm
          _ = (1 - c1) / (1 + c1) := by
              congr 1
              rw [two_mul, sub_eq_add_neg, neg_add, add_assoc, add_neg_cancel_left, ← sub_eq_add_neg]
      rw [h1]
      have h2 : (1 - c1) * (1 + c1) = s1 * s1 := by
        have : (1 - c1) * (1 + c1) = 1 - c1 * c1 := by
          rw [sub_mul, one_mul, mul_add, mul_one, sub_eq_add_neg, neg_add,
              add_assoc, add_neg_cancel_left, ← sub_eq_add_neg]
        rw [this]
        exact (eq_sub_of_add_eq' hunit1).symm
      rw [← h2, mul_div_mul_right _ _ h1pc1_ne]
    rw [← hfac, mul_sub, mul_one]
  rw [hdiff_id]
  have hB1_gt4 : (4 : F) < (2 : F) ^ (n + 2) * (s1 / c1) :=
    lt_trans (inscribed_gt_four heuc hn h1) (inscribed_lt_circumscribed_same hn h1)
  have hs1_sq_pos : 0 < s1 * s1 := mul_pos hs1 hs1
  have hsq_lt4 : (1 + c1) * (1 + c1) < 4 := by
    rw [four_eq]; exact mul_lt_mul'' h1pc1_lt2 h1pc1_lt2 (le_of_lt h1pc1_pos) (le_of_lt h1pc1_pos)
  have hfrac_gt : (s1 * s1) / 4 < (s1 * s1) / ((1 + c1) * (1 + c1)) :=
    div_lt_div_of_pos_left hs1_sq_pos (mul_pos h1pc1_pos h1pc1_pos) hsq_lt4
  have hs1_lb : (1 : F) / (4 : F) ^ n < s1 * s1 := (archimedes_s_sq_bounds hn h1).1
  calc (1 : F) / (4 : F) ^ n
      < s1 * s1 := hs1_lb
    _ = 4 * ((s1 * s1) / 4) := (mul_div_cancel₀ _ four_ne_zero').symm
    _ < ((2 : F) ^ (n + 2) * (s1 / c1)) * ((s1 * s1) / ((1 + c1) * (1 + c1))) :=
        mul_lt_mul'' hB1_gt4 hfrac_gt (le_of_lt four_pos') (le_of_lt (div_pos hs1_sq_pos four_pos'))

private lemma gap_upper_bound (heuc : IsEuclideanField F)
    {n : ℕ} (hn : 1 ≤ n) {c s : F} (hp : ArchimedesPair n c s) :
    (2 : F) ^ (n + 2) * (s / c) - (2 : F) ^ (n + 2) * s < (8 : F) / (2 : F) ^ n := by
  obtain ⟨hunit, _, hs, h1p⟩ := archimedesPair_props hp
  obtain ⟨hc_pos, _⟩ := h1p hn
  have h1pc_gt1 : (1 : F) < 1 + c := lt_add_of_pos_right 1 hc_pos
  have h1pc_pos : 0 < 1 + c := lt_trans zero_lt_one h1pc_gt1
  have hdiff_id : (2 : F) ^ (n + 2) * (s / c) - (2 : F) ^ (n + 2) * s =
      ((2 : F) ^ (n + 2) * (s / c)) * ((s * s) / (1 + c)) := by
    have h1mc : 1 - c = (s * s) / (1 + c) := by
      apply eq_div_of_mul_eq (ne_of_gt h1pc_pos)
      have : (1 - c) * (1 + c) = 1 - c * c := by
        rw [sub_mul, one_mul, mul_add, mul_one, sub_eq_add_neg, neg_add,
            add_assoc, add_neg_cancel_left, ← sub_eq_add_neg]
      rw [this]
      exact (eq_sub_of_add_eq' hunit).symm
    rw [← h1mc, mul_sub, mul_one, mul_assoc, div_mul_cancel₀ _ (ne_of_gt hc_pos)]
  rw [hdiff_id]
  have hB_le8 : (2 : F) ^ (n + 2) * (s / c) ≤ 8 := circumscribed_le_eight heuc hn hp
  have hB_pos : 0 < (2 : F) ^ (n + 2) * (s / c) :=
    mul_pos (pow_two_pos (n + 2)) (div_pos hs hc_pos)
  have hs_sq_pos : 0 < s * s := mul_pos hs hs
  have hfrac_lt : (s * s) / (1 + c) < s * s := by
    simpa [div_one] using div_lt_div_of_pos_left hs_sq_pos zero_lt_one h1pc_gt1
  have hs_ub : s * s ≤ (1 : F) / (2 : F) ^ n := (archimedes_s_sq_bounds hn hp).2
  calc ((2 : F) ^ (n + 2) * (s / c)) * ((s * s) / (1 + c))
      < ((2 : F) ^ (n + 2) * (s / c)) * (s * s) := mul_lt_mul_of_pos_left hfrac_lt hB_pos
    _ ≤ 8 * ((1 : F) / (2 : F) ^ n) :=
        mul_le_mul hB_le8 hs_ub (le_of_lt hs_sq_pos) (le_of_lt eight_pos')
    _ = (8 : F) / (2 : F) ^ n := mul_one_div 8 ((2 : F) ^ n)

private lemma part1_proved (heuc : IsEuclideanField F) :
    (∀ n : ℕ, 1 ≤ n →
      ∃ c s : F,
        ArchimedesPair n c s ∧
        (∀ c' s', ArchimedesPair n c' s' → c' = c ∧ s' = s) ∧
        OnUnitCircle (c, s) ∧
        0 < c ∧ 0 < s ∧
        EuclidDist (c, s) (c, -s) (2 * s) ∧
        EuclidDist (1, s / c) (1, -(s / c)) (2 * (s / c))) ∧
    (∀ a b : F, InInscribedSet a → InCircumscribedSet b → a < b) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ a1 a2 b1 b2 : F,
      IsInscribedPerimeter n a1 → IsInscribedPerimeter (n + 1) a2 →
      IsCircumscribedPerimeter n b1 → IsCircumscribedPerimeter (n + 1) b2 →
      (1 : F) / (4 : F) ^ (n + 1) < a2 - a1 ∧
      (1 : F) / (4 : F) ^ n < b1 - b2 ∧
      0 < b1 - a1 ∧ b1 - a1 < (8 : F) / (2 : F) ^ n) := by
  refine ⟨?_, fun a b ha hb => inscribed_lt_circumscribed_all heuc ha hb, ?_⟩
  · intro n hn
    obtain ⟨c, s, hp⟩ := archimedesPair_exists heuc n
    obtain ⟨hunit, _, hs, h1p⟩ := archimedesPair_props hp
    obtain ⟨hc, _⟩ := h1p hn
    refine ⟨c, s, hp, fun c' s' hp' => archimedesPair_unique hp' hp, hunit, hc, hs, ?_, ?_⟩
    · refine ⟨le_of_lt (mul_pos two_pos' hs), ?_⟩
      simp only [sub_self, zero_mul, zero_add, sub_neg_eq_add, two_mul]
    · refine ⟨le_of_lt (mul_pos two_pos' (div_pos hs hc)), ?_⟩
      simp only [sub_self, zero_mul, zero_add, sub_neg_eq_add, two_mul]
  · intro n hn a1 a2 b1 b2 ha1 ha2 hb1 hb2
    rcases ha1 with ⟨_, c1, s1, hp1, rfl⟩
    rcases ha2 with ⟨_, c2, s2, hp2, rfl⟩
    rcases hb1 with ⟨_, c1', s1', hp1', rfl⟩
    rcases hb2 with ⟨_, c2', s2', hp2', rfl⟩
    obtain ⟨hc1e, hs1e⟩ := archimedesPair_unique hp1' hp1
    obtain ⟨hc2e, hs2e⟩ := archimedesPair_unique hp2' hp2
    subst hc1e; subst hs1e; subst hc2e; subst hs2e
    exact ⟨inscribed_step_lower_bound heuc hn hp1 hp2,
           circumscribed_step_lower_bound heuc hn hp1 hp2,
           sub_pos.mpr (inscribed_lt_circumscribed_same hn hp1),
           gap_upper_bound heuc hn hp1⟩

/-!
## Section 2: Archimedean Uniqueness and Dedekind-Complete Existence
-/

private lemma piGap_bounds (_heuc : IsEuclideanField F) {x : F} (hx : PiGap x) :
    (∀ a, InInscribedSet a → a < x) ∧ (∀ b, InCircumscribedSet b → x < b) := by
  constructor
  · intro a ha
    by_contra hle
    push Not at hle
    exact hx.1 ⟨a, ha, hle⟩
  · intro b hb
    by_contra hle
    push Not at hle
    exact hx.2 ⟨b, hb, hle⟩

private lemma piGap_of_bounds {x : F}
    (hlo : ∀ a, InInscribedSet a → a < x) (hhi : ∀ b, InCircumscribedSet b → x < b) :
    PiGap x := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha, hle⟩; exact not_lt_of_ge hle (hlo a ha)
  · rintro ⟨b, hb, hle⟩; exact not_lt_of_ge hle (hhi b hb)

private lemma archimedean_piGap_unique (heuc : IsEuclideanField F) (harch : IsArchimedean F)
    {x y : F} (hx : PiGap x) (hy : PiGap y) : x = y := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exfalso
    have hd : 0 < y - x := sub_pos.mpr hlt
    obtain ⟨N, hN⟩ := harch (8 / (y - x))
    let n := max 1 N
    have hn1 : 1 ≤ n := le_max_left 1 N
    obtain ⟨c, s, hp⟩ := archimedesPair_exists heuc n
    have ha : (2 : F) ^ (n + 2) * s < x :=
      (piGap_bounds heuc hx).1 _ ⟨n, hn1, c, s, hp, rfl⟩
    have hb : y < (2 : F) ^ (n + 2) * (s / c) :=
      (piGap_bounds heuc hy).2 _ ⟨n, hn1, c, s, hp, rfl⟩
    have hgap : y - x < (8 : F) / (2 : F) ^ n :=
      lt_trans (sub_lt_sub hb ha) (gap_upper_bound heuc hn1 hp)
    have hN_lt_pow : (N : F) < (2 : F) ^ n := by
      have h1 : N < 2 ^ n := lt_of_le_of_lt (le_max_right 1 N) (nat_lt_two_pow n)
      rw [← nat_cast_pow_two]
      exact Nat.cast_lt.mpr h1
    have h8_lt : 8 / (y - x) < (2 : F) ^ n := lt_trans hN hN_lt_pow
    have h8_lt2 : 8 < (2 : F) ^ n * (y - x) := (div_lt_iff₀ hd).mp h8_lt
    have h8_gt2 : (2 : F) ^ n * (y - x) < 8 := by
      have := mul_lt_mul_of_pos_left hgap (pow_two_pos n)
      rwa [mul_div_cancel₀ _ (ne_of_gt (pow_two_pos n))] at this
    exact not_lt_of_ge (le_of_lt h8_lt2) h8_gt2
  · exact heq
  · exfalso
    have hd : 0 < x - y := sub_pos.mpr hgt
    obtain ⟨N, hN⟩ := harch (8 / (x - y))
    let n := max 1 N
    have hn1 : 1 ≤ n := le_max_left 1 N
    obtain ⟨c, s, hp⟩ := archimedesPair_exists heuc n
    have ha : (2 : F) ^ (n + 2) * s < y :=
      (piGap_bounds heuc hy).1 _ ⟨n, hn1, c, s, hp, rfl⟩
    have hb : x < (2 : F) ^ (n + 2) * (s / c) :=
      (piGap_bounds heuc hx).2 _ ⟨n, hn1, c, s, hp, rfl⟩
    have hgap : x - y < (8 : F) / (2 : F) ^ n :=
      lt_trans (sub_lt_sub hb ha) (gap_upper_bound heuc hn1 hp)
    have hN_lt_pow : (N : F) < (2 : F) ^ n := by
      have h1 : N < 2 ^ n := lt_of_le_of_lt (le_max_right 1 N) (nat_lt_two_pow n)
      rw [← nat_cast_pow_two]
      exact Nat.cast_lt.mpr h1
    have h8_lt : 8 / (x - y) < (2 : F) ^ n := lt_trans hN hN_lt_pow
    have h8_lt2 : 8 < (2 : F) ^ n * (x - y) := (div_lt_iff₀ hd).mp h8_lt
    have h8_gt2 : (2 : F) ^ n * (x - y) < 8 := by
      have := mul_lt_mul_of_pos_left hgap (pow_two_pos n)
      rwa [mul_div_cancel₀ _ (ne_of_gt (pow_two_pos n))] at this
    exact not_lt_of_ge (le_of_lt h8_lt2) h8_gt2

private lemma dedekindComplete_archimedean (hdc : IsDedekindComplete F) : IsArchimedean F := by
  intro x
  by_contra h
  push Not at h
  obtain ⟨s, hub, hlub⟩ := hdc (fun y => ∃ N : ℕ, y = (N : F))
    ⟨0, 0, by simp⟩ ⟨x, fun y ⟨N, hN⟩ => hN ▸ h N⟩
  have hnot : ¬ ∀ y, (∃ N : ℕ, y = (N : F)) → y ≤ s - 1 := by
    intro h1
    have hle := hlub (s - 1) h1
    have hlt : s - 1 < s := sub_lt_self s zero_lt_one
    exact not_lt_of_ge hle hlt
  push Not at hnot
  rcases hnot with ⟨y, ⟨N, rfl⟩, hlt⟩
  have hle : ((N + 1 : ℕ) : F) ≤ s := hub _ ⟨N + 1, rfl⟩
  rw [Nat.cast_add, Nat.cast_one] at hle
  have : s < (N : F) + 1 := sub_lt_iff_lt_add.mp hlt
  exact not_lt_of_ge hle this

private lemma dedekindComplete_euclidean (hdc : IsDedekindComplete F) : IsEuclideanField F := by
  intro a ha
  let P : F → Prop := fun y => 0 ≤ y ∧ y * y ≤ a
  have hne : ∃ y, P y := ⟨0, le_refl 0, by rw [zero_mul]; exact le_of_lt ha⟩
  have hbd : ∃ u, ∀ y, P y → y ≤ u := by
    refine ⟨a + 1, fun y ⟨hy0, hysq⟩ => ?_⟩
    by_contra hgt
    push Not at hgt
    have ha1_pos : 0 < a + 1 := add_pos ha zero_lt_one
    have h1 : (a + 1) * (a + 1) < y * y := mul_lt_mul'' hgt hgt (le_of_lt ha1_pos) (le_of_lt ha1_pos)
    have h2 : a < (a + 1) * (a + 1) := by
      have : (a + 1) * (a + 1) = (a * a + a + 1) + a := by
        rw [add_mul, mul_add, one_mul, mul_one]
        simp only [add_assoc, add_left_comm, add_comm]
      rw [this]
      exact lt_add_of_pos_left a (add_pos (add_pos (mul_pos ha ha) ha) zero_lt_one)
    exact not_lt_of_ge hysq (lt_trans h2 h1)
  obtain ⟨s, hub, hlub⟩ := hdc P hne hbd
  have hs0 : 0 ≤ s := hub 0 ⟨le_refl 0, by rw [zero_mul]; exact le_of_lt ha⟩
  refine ⟨s, ?_⟩
  rcases lt_trichotomy (s * s) a with hlt | heq | hgt
  · exfalso
    have hd : 0 < a - s * s := sub_pos.mpr hlt
    have hden_pos : 0 < 2 * s + 2 := add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt two_pos') hs0) two_pos'
    let ε : F := min 1 ((a - s * s) / (2 * s + 2))
    have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hd hden_pos)
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    have hε_le2 : ε ≤ (a - s * s) / (2 * s + 2) := min_le_right _ _
    have hsq_le : (s + ε) * (s + ε) ≤ a := by
      have hexp : (s + ε) * (s + ε) = s * s + ε * (2 * s + ε) := by
        rw [add_mul, mul_add, mul_add, mul_add, two_mul, mul_add, mul_comm ε s]
        simp only [add_assoc]
      rw [hexp]
      have h1 : ε * (2 * s + ε) ≤ ε * (2 * s + 2) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hε_pos)
        exact add_le_add_right (le_trans hε_le1 (le_of_lt one_lt_two)) (2 * s)
      have h2 : ε * (2 * s + 2) ≤ a - s * s :=
        (le_div_iff₀ hden_pos).mp hε_le2
      have h3 : s * s + ε * (2 * s + ε) ≤ s * s + (a - s * s) :=
        add_le_add_right (le_trans h1 h2) (s * s)
      rwa [add_sub_cancel] at h3
    have hmem : P (s + ε) := ⟨add_nonneg hs0 (le_of_lt hε_pos), hsq_le⟩
    exact not_lt_of_ge (hub (s + ε) hmem) (lt_add_of_pos_right s hε_pos)
  · exact heq
  · exfalso
    have hs_pos : 0 < s := by
      rcases eq_or_lt_of_le hs0 with h0 | hpos
      · exfalso; rw [← h0, zero_mul] at hgt; exact not_lt_of_ge (le_of_lt ha) hgt
      · exact hpos
    have hd : 0 < s * s - a := sub_pos.mpr hgt
    have h2s_pos : 0 < 2 * s := mul_pos two_pos' hs_pos
    let ε : F := min s ((s * s - a) / (2 * s))
    have hε_pos : 0 < ε := lt_min hs_pos (div_pos hd h2s_pos)
    have hε_les : ε ≤ s := min_le_left _ _
    have hε_le2 : ε ≤ (s * s - a) / (2 * s) := min_le_right _ _
    have hsq_gt : a < (s - ε) * (s - ε) := by
      have hexp : (s - ε) * (s - ε) = s * s - ε * (2 * s) + ε * ε := by
        rw [sub_mul, mul_sub, mul_sub, two_mul, mul_add, mul_comm ε s]
        simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc, add_left_comm]
      rw [hexp]
      have h1 : ε * (2 * s) ≤ s * s - a := (le_div_iff₀ h2s_pos).mp hε_le2
      have h2 : a ≤ s * s - ε * (2 * s) := le_sub_comm.mp h1
      exact lt_of_le_of_lt h2 (lt_add_of_pos_right _ (mul_pos hε_pos hε_pos))
    have hub' : ∀ y, P y → y ≤ s - ε := by
      intro y ⟨hy0, hysq⟩
      by_contra hlt
      push Not at hlt
      have hse0 : 0 ≤ s - ε := sub_nonneg.mpr hε_les
      have h1 : (s - ε) * (s - ε) < y * y := mul_lt_mul'' hlt hlt hse0 hse0
      exact not_lt_of_ge hysq (lt_trans hsq_gt h1)
    exact not_lt_of_ge (hlub (s - ε) hub') (sub_lt_self s hε_pos)

private lemma part2_proved :
    (IsEuclideanField F → IsArchimedean F →
      ∀ x y : F, PiGap x → PiGap y → x = y) ∧
    (IsDedekindComplete F →
      IsArchimedean F ∧ IsEuclideanField F ∧
      ∃ x : F, PiGap x ∧ ∀ y : F, PiGap y → y = x) := by
  refine ⟨fun heuc harch _ _ hx hy => archimedean_piGap_unique heuc harch hx hy, fun hdc => ?_⟩
  have harch := dedekindComplete_archimedean hdc
  have heuc := dedekindComplete_euclidean hdc
  refine ⟨harch, heuc, ?_⟩
  obtain ⟨c1, s1, hp1⟩ := archimedesPair_exists heuc 1
  have hne : ∃ a, InInscribedSet a := ⟨(2 : F) ^ (1 + 2) * s1, 1, le_refl 1, c1, s1, hp1, rfl⟩
  have hbd : ∃ u, ∀ a, InInscribedSet a → a ≤ u :=
    ⟨(2 : F) ^ (1 + 2) * (s1 / c1), fun a ha =>
      le_of_lt (inscribed_lt_circumscribed_all heuc ha ⟨1, le_refl 1, c1, s1, hp1, rfl⟩)⟩
  obtain ⟨x, hub, hlub⟩ := hdc InInscribedSet hne hbd
  have hx : PiGap x := by
    apply piGap_of_bounds
    · intro a ha
      rcases ha with ⟨n, hn, c, s, hp, rfl⟩
      obtain ⟨c', s', hp'⟩ := archimedesPair_exists heuc (n + 1)
      have hlt : (2 : F) ^ (n + 2) * s < (2 : F) ^ (n + 3) * s' := inscribed_strict_step hp hp'
      have hle : (2 : F) ^ (n + 3) * s' ≤ x :=
        hub _ ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), c', s', hp', rfl⟩
      exact lt_of_lt_of_le hlt hle
    · intro b hb
      rcases hb with ⟨n, hn, c, s, hp, rfl⟩
      obtain ⟨c', s', hp'⟩ := archimedesPair_exists heuc (n + 1)
      have hlt : (2 : F) ^ (n + 3) * (s' / c') < (2 : F) ^ (n + 2) * (s / c) :=
        circumscribed_strict_step hn hp hp'
      have hle : x ≤ (2 : F) ^ (n + 3) * (s' / c') :=
        hlub _ fun a ha => le_of_lt (inscribed_lt_circumscribed_all heuc ha
          ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), c', s', hp', rfl⟩)
      exact lt_of_le_of_lt hle hlt
  exact ⟨x, hx, fun y hy => archimedean_piGap_unique heuc harch hy hx⟩

/-!
## Section 3: Infinitesimal Coset Structure, Non-Archimedean Obstructions, and Automorphisms
-/

private lemma not_archimedean_exists_pos_infinitesimal (hna : ¬ IsArchimedean F) :
    ∃ ε : F, 0 < ε ∧ IsInfinitesimal ε := by
  unfold IsArchimedean at hna
  push Not at hna
  rcases hna with ⟨M, hM⟩
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (by simpa using hM 1)
  refine ⟨M⁻¹, inv_pos.mpr hM_pos, fun N => ?_⟩
  have hN_lt : (N : F) < M := by
    have h1 : ((N + 1 : ℕ) : F) ≤ M := hM (N + 1)
    rw [Nat.cast_add, Nat.cast_one] at h1
    exact lt_of_lt_of_le (lt_add_of_pos_right (N : F) zero_lt_one) h1
  have hpos_prod : 0 ≤ (N : F) * M⁻¹ := mul_nonneg (Nat.cast_nonneg N) (le_of_lt (inv_pos.mpr hM_pos))
  refine ⟨lt_of_lt_of_le (neg_lt_zero.mpr zero_lt_one) hpos_prod, ?_⟩
  rw [← div_eq_mul_inv]
  exact (div_lt_one hM_pos).mpr hN_lt

private lemma infinitesimal_bound_inv {ε : F} (hε : IsInfinitesimal ε) {M : ℕ} (hM : 0 < M) :
    -(1 / (M : F)) < ε ∧ ε < 1 / (M : F) := by
  obtain ⟨hlo, hhi⟩ := hε M
  have hM_pos : (0 : F) < (M : F) := Nat.cast_pos.mpr hM
  constructor
  · rw [← neg_div]
    exact (div_lt_iff₀ hM_pos).mpr (by rw [mul_comm]; exact hlo)
  · exact (lt_div_iff₀ hM_pos).mpr (by rw [mul_comm]; exact hhi)

private lemma piGap_iff_infinitesimal (heuc : IsEuclideanField F) {x : F} (hx : PiGap x) (y : F) :
    PiGap y ↔ IsInfinitesimal (y - x) := by
  constructor
  · intro hy N
    rcases eq_or_ne N 0 with rfl | hN0
    · simp [zero_lt_one, neg_lt_zero.mpr zero_lt_one]
    · let n := max 1 (8 * N)
      have hn1 : 1 ≤ n := le_max_left 1 (8 * N)
      obtain ⟨c, s, hp⟩ := archimedesPair_exists heuc n
      have hax : (2 : F) ^ (n + 2) * s < x := (piGap_bounds heuc hx).1 _ ⟨n, hn1, c, s, hp, rfl⟩
      have hbx : x < (2 : F) ^ (n + 2) * (s / c) := (piGap_bounds heuc hx).2 _ ⟨n, hn1, c, s, hp, rfl⟩
      have hay : (2 : F) ^ (n + 2) * s < y := (piGap_bounds heuc hy).1 _ ⟨n, hn1, c, s, hp, rfl⟩
      have hby : y < (2 : F) ^ (n + 2) * (s / c) := (piGap_bounds heuc hy).2 _ ⟨n, hn1, c, s, hp, rfl⟩
      have hgap : (2 : F) ^ (n + 2) * (s / c) - (2 : F) ^ (n + 2) * s < (8 : F) / (2 : F) ^ n :=
        gap_upper_bound heuc hn1 hp
      have hN_pos : (0 : F) < (N : F) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      have h8N_lt : (N : F) * ((8 : F) / (2 : F) ^ n) < 1 := by
        have h1 : 8 * N < 2 ^ n := lt_of_le_of_lt (le_max_right 1 (8 * N)) (nat_lt_two_pow n)
        have h2 : (N : F) * 8 < (2 : F) ^ n := by
          rw [← nat_cast_pow_two, mul_comm]
          have : ((8 * N : ℕ) : F) < ((2 ^ n : ℕ) : F) := Nat.cast_lt.mpr h1
          simpa [Nat.cast_mul, Nat.cast_ofNat] using this
        rw [← mul_div_assoc]
        exact (div_lt_one (pow_two_pos n)).mpr h2
      have hhi : y - x < (8 : F) / (2 : F) ^ n := lt_trans (sub_lt_sub hby hax) hgap
      have hlo : -((8 : F) / (2 : F) ^ n) < y - x := by
        have : x - y < (8 : F) / (2 : F) ^ n := lt_trans (sub_lt_sub hbx hay) hgap
        have := neg_lt_neg this
        rwa [neg_sub] at this
      constructor
      · have h1 := mul_lt_mul_of_pos_left hlo hN_pos
        rw [mul_neg] at h1
        exact lt_trans (neg_lt_neg h8N_lt) h1
      · exact lt_trans (mul_lt_mul_of_pos_left hhi hN_pos) h8N_lt
  · intro hinf
    apply piGap_of_bounds
    · intro a ha
      rcases ha with ⟨n, hn, c, s, hp, rfl⟩
      obtain ⟨c', s', hp'⟩ := archimedesPair_exists heuc (n + 1)
      have hstep := inscribed_step_lower_bound heuc hn hp hp'
      have hx' : (2 : F) ^ (n + 3) * s' < x :=
        (piGap_bounds heuc hx).1 _ ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), c', s', hp', rfl⟩
      have h4pos : 0 < 4 ^ (n + 1) := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.one_le_pow _ 4 (by decide))
      obtain ⟨hlo, _⟩ := infinitesimal_bound_inv hinf h4pos
      rw [nat_cast_pow_four] at hlo
      have h1 : (2 : F) ^ (n + 2) * s < (2 : F) ^ (n + 3) * s' - 1 / (4 : F) ^ (n + 1) :=
        lt_sub_comm.mp hstep
      have h2 : (2 : F) ^ (n + 3) * s' - 1 / (4 : F) ^ (n + 1) < x + (y - x) := by
        rw [sub_eq_add_neg]
        exact add_lt_add hx' hlo
      rw [add_sub_cancel] at h2
      exact lt_trans h1 h2
    · intro b hb
      rcases hb with ⟨n, hn, c, s, hp, rfl⟩
      obtain ⟨c', s', hp'⟩ := archimedesPair_exists heuc (n + 1)
      have hstep := circumscribed_step_lower_bound heuc hn hp hp'
      have hx' : x < (2 : F) ^ (n + 3) * (s' / c') :=
        (piGap_bounds heuc hx).2 _ ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), c', s', hp', rfl⟩
      have h4pos : 0 < 4 ^ n := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.one_le_pow _ 4 (by decide))
      obtain ⟨_, hhi⟩ := infinitesimal_bound_inv hinf h4pos
      rw [nat_cast_pow_four] at hhi
      have h1 : x + (y - x) < (2 : F) ^ (n + 3) * (s' / c') + 1 / (4 : F) ^ n :=
        add_lt_add hx' hhi
      rw [add_sub_cancel] at h1
      have h2 : (2 : F) ^ (n + 3) * (s' / c') + 1 / (4 : F) ^ n < (2 : F) ^ (n + 2) * (s / c) :=
        add_lt_of_lt_sub_left hstep
      exact lt_trans h1 h2

private lemma infinitesimal_int_mul {ε : F} (hε : IsInfinitesimal ε) (k : ℤ) :
    IsInfinitesimal ((k : F) * ε) := by
  intro N
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · have h := hε (N * m)
    rw [Nat.cast_mul, mul_assoc] at h
    simpa [Int.cast_natCast] using h
  · have h := hε (N * m)
    rw [Nat.cast_mul, mul_assoc] at h
    rw [Int.cast_neg, Int.cast_natCast, neg_mul, mul_neg]
    exact ⟨neg_lt_neg h.2, by simpa using neg_lt_neg h.1⟩

private lemma part3_proved (heuc : IsEuclideanField F) :
    (∀ x : F, PiGap x → ∀ y : F, PiGap y ↔ IsInfinitesimal (y - x)) ∧
    (¬ IsArchimedean F → (∃ x : F, PiGap x) →
      ∃ f : ℤ → F, (∀ k : ℤ, PiGap (f k)) ∧ (∀ j k : ℤ, f j = f k → j = k)) := by
  refine ⟨fun x hx y => piGap_iff_infinitesimal heuc hx y, fun hna ⟨x, hx⟩ => ?_⟩
  obtain ⟨ε, hε_pos, hε_inf⟩ := not_archimedean_exists_pos_infinitesimal hna
  refine ⟨fun k => x + (k : F) * ε, fun k => ?_, fun j k hjk => ?_⟩
  · refine (piGap_iff_infinitesimal heuc hx _).mpr ?_
    rw [add_sub_cancel_left]
    exact infinitesimal_int_mul hε_inf k
  · have h1 : (j : F) * ε = (k : F) * ε := add_left_cancel hjk
    have h2 : (j : F) = (k : F) := mul_right_cancel₀ (ne_of_gt hε_pos) h1
    rcases lt_trichotomy j k with hlt | heq | hgt
    · exfalso
      have : (j : F) < (k : F) := Int.cast_lt.mpr hlt
      exact ne_of_lt this h2
    · exact heq
    · exfalso
      have : (k : F) < (j : F) := Int.cast_lt.mpr hgt
      exact ne_of_lt this h2.symm

private lemma part4_proved (heuc : IsEuclideanField F) (hna : ¬ IsArchimedean F) :
    (¬ ∃ s : F, (∀ a, InInscribedSet a → a ≤ s) ∧
                (∀ u, (∀ a, InInscribedSet a → a ≤ u) → s ≤ u)) ∧
    (¬ ∃ i : F, (∀ b, InCircumscribedSet b → i ≤ b) ∧
                (∀ l, (∀ b, InCircumscribedSet b → l ≤ b) → l ≤ i)) ∧
    (∀ L : F, ∃ ε : F, 0 < ε ∧
      (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ a : F,
        IsInscribedPerimeter n a ∧ (a ≤ L - ε ∨ L + ε ≤ a)) ∧
      (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ b : F,
        IsCircumscribedPerimeter n b ∧ (b ≤ L - ε ∨ L + ε ≤ b))) := by
  obtain ⟨δ, hδ_pos, hδ_inf⟩ := not_archimedean_exists_pos_infinitesimal hna
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, hub, hlub⟩
    have hub' : ∀ a, InInscribedSet a → a ≤ s - δ := by
      rintro a ⟨n, hn, c, s0, hp, rfl⟩
      obtain ⟨c', s', hp'⟩ := archimedesPair_exists heuc (n + 1)
      have hstep := inscribed_step_lower_bound heuc hn hp hp'
      have hle' : (2 : F) ^ (n + 3) * s' ≤ s :=
        hub _ ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), c', s', hp', rfl⟩
      have h4pos : 0 < 4 ^ (n + 1) := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.one_le_pow _ 4 (by decide))
      have hδ_lt : δ < 1 / (4 : F) ^ (n + 1) := by
        rw [← nat_cast_pow_four]; exact (infinitesimal_bound_inv hδ_inf h4pos).2
      have h1 : (2 : F) ^ (n + 2) * s0 < (2 : F) ^ (n + 3) * s' - 1 / (4 : F) ^ (n + 1) :=
        lt_sub_comm.mp hstep
      have h2 : (2 : F) ^ (n + 3) * s' - 1 / (4 : F) ^ (n + 1) < s - δ := by
        rw [sub_eq_add_neg, sub_eq_add_neg]
        exact add_lt_add_of_le_of_lt hle' (neg_lt_neg hδ_lt)
      exact le_of_lt (lt_trans h1 h2)
    exact not_lt_of_ge (hlub (s - δ) hub') (sub_lt_self s hδ_pos)
  · rintro ⟨i, hlb, hglb⟩
    have hlb' : ∀ b, InCircumscribedSet b → i + δ ≤ b := by
      rintro b ⟨n, hn, c, s0, hp, rfl⟩
      obtain ⟨c', s', hp'⟩ := archimedesPair_exists heuc (n + 1)
      have hstep := circumscribed_step_lower_bound heuc hn hp hp'
      have hle' : i ≤ (2 : F) ^ (n + 3) * (s' / c') :=
        hlb _ ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), c', s', hp', rfl⟩
      have h4pos : 0 < 4 ^ n := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.one_le_pow _ 4 (by decide))
      have hδ_lt : δ < 1 / (4 : F) ^ n := by
        rw [← nat_cast_pow_four]; exact (infinitesimal_bound_inv hδ_inf h4pos).2
      have h1 : i + δ < (2 : F) ^ (n + 3) * (s' / c') + 1 / (4 : F) ^ n :=
        add_lt_add_of_le_of_lt hle' hδ_lt
      have h2 : (2 : F) ^ (n + 3) * (s' / c') + 1 / (4 : F) ^ n < (2 : F) ^ (n + 2) * (s0 / c) :=
        add_lt_of_lt_sub_left hstep
      exact le_of_lt (lt_trans h1 h2)
    exact not_lt_of_ge (hglb (i + δ) hlb') (lt_add_of_pos_right i hδ_pos)
  · intro L
    refine ⟨δ / 2, div_pos hδ_pos two_pos', ?_, ?_⟩
    · intro N
      let n := max 1 N
      have hn1 : 1 ≤ n := le_max_left 1 N
      have hnN : N ≤ n := le_max_right 1 N
      obtain ⟨c1, s1, hp1⟩ := archimedesPair_exists heuc n
      obtain ⟨c2, s2, hp2⟩ := archimedesPair_exists heuc (n + 1)
      let a1 := (2 : F) ^ (n + 2) * s1
      let a2 := (2 : F) ^ (n + 3) * s2
      by_cases h1 : a1 ≤ L - δ / 2 ∨ L + δ / 2 ≤ a1
      · exact ⟨n, hnN, a1, ⟨hn1, c1, s1, hp1, rfl⟩, h1⟩
      · refine ⟨n + 1, le_trans hnN (Nat.le_succ n), a2,
          ⟨Nat.succ_le_succ (Nat.zero_le n), c2, s2, hp2, rfl⟩, ?_⟩
        push Not at h1
        right
        have hstep := inscribed_step_lower_bound heuc hn1 hp1 hp2
        have h4pos : 0 < 4 ^ (n + 1) := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.one_le_pow _ 4 (by decide))
        have hδ_lt : δ < 1 / (4 : F) ^ (n + 1) := by
          rw [← nat_cast_pow_four]; exact (infinitesimal_bound_inv hδ_inf h4pos).2
        have hdiff : δ < a2 - a1 := lt_trans hδ_lt hstep
        have hsum : (L - δ / 2) + δ < a1 + (a2 - a1) := add_lt_add h1.1 hdiff
        rw [add_sub_cancel] at hsum
        have hlhs : L - δ / 2 + δ = L + δ / 2 := by
          have hhalf : -(δ / 2) + δ = δ / 2 := by
            calc -(δ / 2) + δ = -(δ / 2) + (δ / 2 + δ / 2) := by rw [add_halves]
              _ = δ / 2 := neg_add_cancel_left _ _
          rw [sub_eq_add_neg, add_assoc, hhalf]
        rw [hlhs] at hsum
        exact le_of_lt hsum
    · intro N
      let n := max 1 N
      have hn1 : 1 ≤ n := le_max_left 1 N
      have hnN : N ≤ n := le_max_right 1 N
      obtain ⟨c1, s1, hp1⟩ := archimedesPair_exists heuc n
      obtain ⟨c2, s2, hp2⟩ := archimedesPair_exists heuc (n + 1)
      let b1 := (2 : F) ^ (n + 2) * (s1 / c1)
      let b2 := (2 : F) ^ (n + 3) * (s2 / c2)
      by_cases h1 : b1 ≤ L - δ / 2 ∨ L + δ / 2 ≤ b1
      · exact ⟨n, hnN, b1, ⟨hn1, c1, s1, hp1, rfl⟩, h1⟩
      · refine ⟨n + 1, le_trans hnN (Nat.le_succ n), b2,
          ⟨Nat.succ_le_succ (Nat.zero_le n), c2, s2, hp2, rfl⟩, ?_⟩
        push Not at h1
        left
        have hstep := circumscribed_step_lower_bound heuc hn1 hp1 hp2
        have h4pos : 0 < 4 ^ n := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.one_le_pow _ 4 (by decide))
        have hδ_lt : δ < 1 / (4 : F) ^ n := by
          rw [← nat_cast_pow_four]; exact (infinitesimal_bound_inv hδ_inf h4pos).2
        have hdiff : δ < b1 - b2 := lt_trans hδ_lt hstep
        have hsub : b2 < b1 - δ := lt_sub_comm.mp hdiff
        have h2 : b1 - δ < (L + δ / 2) - δ := sub_lt_sub_right h1.2 δ
        have hrhs : L + δ / 2 - δ = L - δ / 2 := by
          have hhalf : δ / 2 - δ = -(δ / 2) := by
            calc δ / 2 - δ = δ / 2 - (δ / 2 + δ / 2) := by rw [add_halves]
              _ = -(δ / 2) := by rw [sub_add_eq_sub_sub, sub_self, zero_sub]
          rw [add_sub_assoc, hhalf, ← sub_eq_add_neg]
        rw [hrhs] at h2
        exact le_of_lt (lt_trans hsub h2)

private lemma emb_map_zero {R E : Type*}
    [Field R] [LinearOrder R] [IsOrderedRing R]
    [Field E] [LinearOrder E] [IsOrderedRing E]
    (ι : OrderFieldEmb R E) : ι.toFun 0 = 0 := by
  have h := ι.map_add 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero (ι.toFun 0)).symm)

private lemma emb_map_neg {R E : Type*}
    [Field R] [LinearOrder R] [IsOrderedRing R]
    [Field E] [LinearOrder E] [IsOrderedRing E]
    (ι : OrderFieldEmb R E) (x : R) : ι.toFun (-x) = -(ι.toFun x) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← ι.map_add, neg_add_cancel, emb_map_zero]

private lemma emb_map_sub {R E : Type*}
    [Field R] [LinearOrder R] [IsOrderedRing R]
    [Field E] [LinearOrder E] [IsOrderedRing E]
    (ι : OrderFieldEmb R E) (x y : R) : ι.toFun (x - y) = ι.toFun x - ι.toFun y := by
  rw [sub_eq_add_neg, ι.map_add, emb_map_neg, ← sub_eq_add_neg]

private lemma emb_map_two {R E : Type*}
    [Field R] [LinearOrder R] [IsOrderedRing R]
    [Field E] [LinearOrder E] [IsOrderedRing E]
    (ι : OrderFieldEmb R E) : ι.toFun 2 = 2 := by
  rw [← one_add_one_eq_two, ι.map_add, ι.map_one, one_add_one_eq_two]

private lemma emb_map_pow_two {R E : Type*}
    [Field R] [LinearOrder R] [IsOrderedRing R]
    [Field E] [LinearOrder E] [IsOrderedRing E]
    (ι : OrderFieldEmb R E) (n : ℕ) : ι.toFun ((2 : R) ^ n) = (2 : E) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ι.map_one]
  | succ k ih => rw [pow_succ, pow_succ, ι.map_mul, ih, emb_map_two]

private lemma emb_map_div {R E : Type*}
    [Field R] [LinearOrder R] [IsOrderedRing R]
    [Field E] [LinearOrder E] [IsOrderedRing E]
    (ι : OrderFieldEmb R E) (x y : R) (hy : y ≠ 0) :
    ι.toFun (x / y) = ι.toFun x / ι.toFun y := by
  have hy' : ι.toFun y ≠ 0 := by
    intro h0
    rcases lt_trichotomy y 0 with hlt | heq | hgt
    · exact ne_of_lt (by simpa [emb_map_zero] using ι.map_lt y 0 hlt) h0
    · exact hy heq
    · exact ne_of_gt (by simpa [emb_map_zero] using ι.map_lt 0 y hgt) h0
  apply eq_div_of_mul_eq hy'
  rw [← ι.map_mul, div_mul_cancel₀ _ hy]

private lemma emb_map_le_iff {R E : Type*}
    [Field R] [LinearOrder R] [IsOrderedRing R]
    [Field E] [LinearOrder E] [IsOrderedRing E]
    (ι : OrderFieldEmb R E) (x y : R) : ι.toFun x ≤ ι.toFun y ↔ x ≤ y := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    exact not_lt_of_ge h (ι.map_lt y x hlt)
  · intro h
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact le_refl _
    · exact le_of_lt (ι.map_lt x y hlt)

private lemma emb_archimedesPair {R E : Type*}
    [Field R] [LinearOrder R] [IsOrderedRing R]
    [Field E] [LinearOrder E] [IsOrderedRing E]
    (ι : OrderFieldEmb R E) {n : ℕ} {c s : R} (hp : ArchimedesPair n c s) :
    ArchimedesPair n (ι.toFun c) (ι.toFun s) := by
  induction n generalizing c s with
  | zero =>
    rcases hp with ⟨rfl, rfl⟩
    exact ⟨emb_map_zero ι, ι.map_one⟩
  | succ k ih =>
    rcases hp with ⟨c', s', hp', hc, hs, hcsq, hssq⟩
    refine ⟨ι.toFun c', ι.toFun s', ih hp', ?_, ?_, ?_, ?_⟩
    · simpa [emb_map_zero] using ι.map_lt 0 c hc
    · simpa [emb_map_zero] using ι.map_lt 0 s hs
    · rw [← ι.map_mul, hcsq, emb_map_div ι _ _ two_ne_zero', ι.map_add, ι.map_one, emb_map_two]
    · rw [← ι.map_mul, hssq, emb_map_div ι _ _ two_ne_zero', emb_map_sub, ι.map_one, emb_map_two]

private def aut_to_emb (σ : OrderFieldAut F) : OrderFieldEmb F F :=
  ⟨σ.toFun, σ.map_one, σ.map_add, σ.map_mul, σ.map_lt⟩

private lemma part5_proved (σ : OrderFieldAut F) :
    (∀ a : F, InInscribedSet a → σ.toFun a = a) ∧
    (∀ b : F, InCircumscribedSet b → σ.toFun b = b) ∧
    (∀ x : F, PiGap x ↔ PiGap (σ.toFun x)) := by
  let ι := aut_to_emb σ
  have hfixA : ∀ a : F, InInscribedSet a → σ.toFun a = a := by
    rintro a ⟨n, hn, c, s, hp, rfl⟩
    have hp' : ArchimedesPair n (σ.toFun c) (σ.toFun s) := emb_archimedesPair ι hp
    obtain ⟨_, hs⟩ := archimedesPair_unique hp' hp
    change ι.toFun ((2 : F) ^ (n + 2) * s) = (2 : F) ^ (n + 2) * s
    rw [ι.map_mul, emb_map_pow_two ι, show ι.toFun s = s from hs]
  have hfixB : ∀ b : F, InCircumscribedSet b → σ.toFun b = b := by
    rintro b ⟨n, hn, c, s, hp, rfl⟩
    have hp' : ArchimedesPair n (σ.toFun c) (σ.toFun s) := emb_archimedesPair ι hp
    obtain ⟨hc, hs⟩ := archimedesPair_unique hp' hp
    have hc_ne : c ≠ 0 := ne_of_gt ((archimedesPair_props hp).2.2.2 hn).1
    change ι.toFun ((2 : F) ^ (n + 2) * (s / c)) = (2 : F) ^ (n + 2) * (s / c)
    rw [ι.map_mul, emb_map_pow_two ι, emb_map_div ι s c hc_ne,
        show ι.toFun s = s from hs, show ι.toFun c = c from hc]
  refine ⟨hfixA, hfixB, fun x => ?_⟩
  constructor
  · rintro ⟨hnA, hnB⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, hle⟩
      have : σ.toFun x ≤ σ.toFun a := by rwa [hfixA a ha]
      exact hnA ⟨a, ha, (emb_map_le_iff ι x a).mp this⟩
    · rintro ⟨b, hb, hle⟩
      have : σ.toFun b ≤ σ.toFun x := by rwa [hfixB b hb]
      exact hnB ⟨b, hb, (emb_map_le_iff ι b x).mp this⟩
  · rintro ⟨hnA, hnB⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, hle⟩
      have h1 : σ.toFun x ≤ σ.toFun a := (emb_map_le_iff ι x a).mpr hle
      rw [hfixA a ha] at h1
      exact hnA ⟨a, ha, h1⟩
    · rintro ⟨b, hb, hle⟩
      have h1 : σ.toFun b ≤ σ.toFun x := (emb_map_le_iff ι b x).mpr hle
      rw [hfixB b hb] at h1
      exact hnB ⟨b, hb, h1⟩

end Archimedes

/-!
## Section 4: Constructive Dyadic Formal Laurent Series Field `R((t^{1/2^∞}))`
-/

section DyadicField

private lemma exists_least_nat {P : ℕ → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m < n, ¬ P m := by
  rcases h with ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ m < n, P m
    · rcases hlt with ⟨m, hmn, hm⟩
      exact ih m hmn hm
    · push Not at hlt
      exact ⟨n, hn, hlt⟩

private noncomputable def natFind {P : ℕ → Prop} (h : ∃ n, P n) : ℕ :=
  Classical.choose (exists_least_nat h)

private lemma natFind_spec {P : ℕ → Prop} (h : ∃ n, P n) : P (natFind h) :=
  (Classical.choose_spec (exists_least_nat h)).1

private lemma natFind_min {P : ℕ → Prop} (h : ∃ n, P n) {m : ℕ} (hm : m < natFind h) : ¬ P m :=
  (Classical.choose_spec (exists_least_nat h)).2 m hm

private def finSum {R : Type*} [Field R] : ℕ → (ℕ → R) → R
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

private lemma finSum_zero {R : Type*} [Field R] (n : ℕ) :
    finSum n (fun _ => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [finSum, ih]

private lemma finSum_congr {R : Type*} [Field R] {n : ℕ} {f g : ℕ → R}
    (h : ∀ i, i < n → f i = g i) : finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private lemma finSum_add {R : Type*} [Field R] (n : ℕ) (f g : ℕ → R) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum, ih]
    simp only [add_assoc, add_left_comm]

private lemma finSum_neg {R : Type*} [Field R] (n : ℕ) (f : ℕ → R) :
    finSum n (fun i => -f i) = -(finSum n f) := by
  induction n with
  | zero => simp [finSum]
  | succ k ih => simp [finSum, ih, neg_add_rev, add_comm]

private lemma finSum_mul_left {R : Type*} [Field R] (c : R) (n : ℕ) (f : ℕ → R) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih => simp [finSum, ih, mul_add]

private lemma finSum_mul_right {R : Type*} [Field R] (c : R) (n : ℕ) (f : ℕ → R) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp [finSum]
  | succ k ih => simp [finSum, ih, add_mul]

private lemma finSum_eq_zero {R : Type*} [Field R] {n : ℕ} {f : ℕ → R}
    (h : ∀ i, i < n → f i = 0) : finSum n f = 0 := by
  rw [finSum_congr h, finSum_zero]

private lemma finSum_single {R : Type*} [Field R] (n j : ℕ) (hj : j < n) (a : R) :
    finSum n (fun i => if i = j then a else 0) = a := by
  induction n with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    simp only [finSum]
    by_cases hkj : k = j
    · subst hkj
      rw [finSum_eq_zero (fun i hi => if_neg (Nat.ne_of_lt hi)), zero_add, if_pos rfl]
    · have hj' : j < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) (Ne.symm hkj)
      rw [ih hj', if_neg hkj, add_zero]

private lemma finSum_shift_zero {R : Type*} [Field R] (n : ℕ) (f : ℕ → R) :
    finSum (n + 1) f = f 0 + finSum n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum] at ih ⊢
    rw [ih, add_assoc]

private lemma finSum_rev {R : Type*} [Field R] (n : ℕ) (f : ℕ → R) :
    finSum (n + 1) (fun i => f (n - i)) = finSum (n + 1) f := by
  induction n generalizing f with
  | zero => simp [finSum]
  | succ k ih =>
    rw [finSum_shift_zero (k + 1) (fun i => f (k + 1 - i))]
    have h0 : k + 1 - 0 = k + 1 := rfl
    rw [h0]
    have hsub : finSum (k + 1) (fun i => f (k + 1 - (i + 1))) = finSum (k + 1) f := by
      simpa [Nat.succ_sub_succ] using ih f
    rw [hsub, add_comm, ← finSum]

private lemma finSum_extend_right {R : Type*} [Field R] {m n : ℕ} (hmn : m ≤ n) {f : ℕ → R}
    (hz : ∀ i, m ≤ i → i < n → f i = 0) : finSum m f = finSum n f := by
  induction hmn with
  | refl => rfl
  | @step k hmk ih =>
    simp only [finSum]
    rw [hz k hmk (Nat.lt_succ_self k), add_zero]
    exact ih (fun i hi1 hi2 => hz i hi1 (Nat.lt_succ_of_lt hi2))

private lemma finSum_extend_left {R : Type*} [Field R] (s n : ℕ) (f : ℕ → R)
    (hz : ∀ i, i < s → f i = 0) :
    finSum (s + n) f = finSum n (fun i => f (s + i)) := by
  induction n with
  | zero =>
    rw [Nat.add_zero, finSum]
    exact finSum_eq_zero hz
  | succ k ih =>
    rw [← Nat.add_assoc, finSum, finSum, ih]

private lemma finSum_cauchy_assoc {R : Type*} [Field R] (n : ℕ) (f g h : ℕ → R) :
    finSum (n + 1) (fun i => finSum (i + 1) (fun j => f j * g (i - j)) * h (n - i)) =
    finSum (n + 1) (fun j => f j * finSum (n - j + 1) (fun k => g k * h (n - j - k))) := by
  induction n generalizing h with
  | zero => simp [finSum, mul_assoc]
  | succ m ih =>
    -- Peel off i = m + 1 on LHS
    rw [finSum]
    have hlast_lhs : finSum (m + 1 + 1) (fun j => f j * g (m + 1 - j)) * h (m + 1 - (m + 1)) =
        finSum (m + 1) (fun j => f j * (g (m + 1 - j) * h 0)) + f (m + 1) * (g 0 * h 0) := by
      rw [Nat.sub_self, finSum, Nat.sub_self, add_mul, ← finSum_mul_right, mul_assoc]
      congr 1
      apply finSum_congr
      intro j _
      rw [mul_assoc]
    -- Apply IH to the first m + 1 terms on LHS (with h shifted by 1)
    have hfirst_lhs :
        finSum (m + 1) (fun i => finSum (i + 1) (fun j => f j * g (i - j)) * h (m + 1 - i)) =
        finSum (m + 1) (fun j => f j * finSum (m - j + 1) (fun k => g k * h (m + 1 - j - k))) := by
      have h1 : finSum (m + 1) (fun i => finSum (i + 1) (fun j => f j * g (i - j)) * h (m + 1 - i)) =
          finSum (m + 1) (fun i => finSum (i + 1) (fun j => f j * g (i - j)) * h ((m - i) + 1)) := by
        apply finSum_congr
        intro i hi
        have him : i ≤ m := Nat.lt_succ_iff.mp hi
        rw [show m + 1 - i = (m - i) + 1 by omega]
      rw [h1, ih (fun t => h (t + 1))]
      apply finSum_congr
      intro j hj
      congr 1
      apply finSum_congr
      intro k hk
      have hjk : j + k ≤ m := by omega
      rw [show m - j - k + 1 = m + 1 - j - k by omega]
    rw [hfirst_lhs, hlast_lhs, ← add_assoc, ← finSum_add]
    -- Peel off j = m + 1 on RHS
    symm
    rw [finSum, Nat.sub_self]
    have hlast_rhs : f (m + 1) * finSum (0 + 1) (fun k => g k * h (0 - k)) = f (m + 1) * (g 0 * h 0) := by
      simp [finSum]
    rw [hlast_rhs]
    congr 1
    apply finSum_congr
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp hj
    have hidx : m + 1 - j = (m - j) + 1 := by omega
    rw [hidx, finSum, Nat.sub_self, mul_add]

private lemma two_pow_int_pos (d : ℕ) : (0 : ℤ) < (2 : ℤ) ^ d :=
  pow_pos (by decide : (0 : ℤ) < 2) d

private lemma two_pow_int_ne_zero (d : ℕ) : ((2 : ℤ) ^ d) ≠ 0 :=
  ne_of_gt (two_pow_int_pos d)

/-- Raw representation of a dyadic formal Laurent series in `R((t^{1/2^k}))`:
    `k` is the dyadic level (exponents are `m / 2^k`), `v` is a lower bound on the support,
    and `c : ℤ → R` gives the coefficient of `t^{m / 2^k}`. -/
private structure RawDyadic (R : Type*) [Field R] where
  k : ℕ
  v : ℤ
  c : ℤ → R
  zero_lt : ∀ m : ℤ, m < v → c m = 0

private def rawLift {R : Type*} [Field R] (x : RawDyadic R) (d : ℕ) : RawDyadic R where
  k := x.k + d
  v := (2 : ℤ) ^ d * x.v
  c := fun m => if (2 : ℤ) ^ d ∣ m then x.c (m / (2 : ℤ) ^ d) else 0
  zero_lt := by
    intro m hm
    split_ifs with hdvd
    · rcases hdvd with ⟨q, rfl⟩
      rw [Int.mul_ediv_cancel_left q (two_pow_int_ne_zero d)]
      apply x.zero_lt
      by_contra hge
      push Not at hge
      exact not_lt_of_ge (mul_le_mul_of_nonneg_left hge (le_of_lt (two_pow_int_pos d))) hm
    · rfl

private lemma rawLift_zero_d {R : Type*} [Field R] (x : RawDyadic R) (m : ℤ) :
    (rawLift x 0).c m = x.c m := by
  simp [rawLift]

private lemma rawLift_add_c {R : Type*} [Field R] (x : RawDyadic R) (d1 d2 : ℕ) (m : ℤ) :
    (rawLift (rawLift x d1) d2).c m = (rawLift x (d1 + d2)).c m := by
  simp only [rawLift]
  have hp : (2 : ℤ) ^ (d1 + d2) = (2 : ℤ) ^ d1 * (2 : ℤ) ^ d2 := pow_add 2 d1 d2
  have h1ne : (2 : ℤ) ^ d1 ≠ 0 := two_pow_int_ne_zero d1
  have h2ne : (2 : ℤ) ^ d2 ≠ 0 := two_pow_int_ne_zero d2
  by_cases h2 : (2 : ℤ) ^ d2 ∣ m
  · rcases h2 with ⟨q, rfl⟩
    rw [if_pos ⟨q, rfl⟩, Int.mul_ediv_cancel_left q h2ne]
    by_cases h1 : (2 : ℤ) ^ d1 ∣ q
    · rcases h1 with ⟨r, rfl⟩
      have hdvd : (2 : ℤ) ^ (d1 + d2) ∣ (2 : ℤ) ^ d2 * ((2 : ℤ) ^ d1 * r) := by
        refine ⟨r, ?_⟩
        rw [hp]; simp only [mul_assoc, mul_left_comm]
      rw [if_pos ⟨r, rfl⟩, if_pos hdvd, Int.mul_ediv_cancel_left r h1ne]
      have hdiv : (2 : ℤ) ^ d2 * ((2 : ℤ) ^ d1 * r) / (2 : ℤ) ^ (d1 + d2) = r := by
        have heq : (2 : ℤ) ^ d2 * ((2 : ℤ) ^ d1 * r) = (2 : ℤ) ^ (d1 + d2) * r := by
          rw [hp]; simp only [mul_assoc, mul_left_comm]
        rw [heq, Int.mul_ediv_cancel_left r (two_pow_int_ne_zero (d1 + d2))]
      rw [hdiv]
    · have hndvd : ¬ (2 : ℤ) ^ (d1 + d2) ∣ (2 : ℤ) ^ d2 * q := by
        rintro ⟨r, hr⟩
        apply h1
        refine ⟨r, ?_⟩
        have hr' : (2 : ℤ) ^ d2 * q = (2 : ℤ) ^ d2 * ((2 : ℤ) ^ d1 * r) := by
          rw [hr, hp]; simp only [mul_assoc, mul_left_comm]
        exact mul_left_cancel₀ h2ne hr'
      rw [if_neg h1, if_neg hndvd]
  · have hndvd : ¬ (2 : ℤ) ^ (d1 + d2) ∣ m := by
      rintro ⟨r, rfl⟩
      apply h2
      refine ⟨(2 : ℤ) ^ d1 * r, ?_⟩
      rw [hp]; simp only [mul_assoc, mul_left_comm]
    rw [if_neg h2, if_neg hndvd]

private def rawEquiv {R : Type*} [Field R] (x y : RawDyadic R) : Prop :=
  ∃ K : ℕ, x.k ≤ K ∧ y.k ≤ K ∧
    ∀ m : ℤ, (rawLift x (K - x.k)).c m = (rawLift y (K - y.k)).c m

private lemma rawEquiv_at_any_K {R : Type*} [Field R] {x y : RawDyadic R}
    (h : rawEquiv x y) {K : ℕ} (hx : x.k ≤ K) (hy : y.k ≤ K) (m : ℤ) :
    (rawLift x (K - x.k)).c m = (rawLift y (K - y.k)).c m := by
  rcases h with ⟨K0, hx0, hy0, h0⟩
  let K1 := max K K0
  have h1 : ∀ n : ℤ, (rawLift x (K1 - x.k)).c n = (rawLift y (K1 - y.k)).c n := by
    intro n
    have hx1 : K1 - x.k = (K0 - x.k) + (K1 - K0) := by omega
    have hy1 : K1 - y.k = (K0 - y.k) + (K1 - K0) := by omega
    rw [hx1, hy1, ← rawLift_add_c, ← rawLift_add_c]
    change (if (2 : ℤ) ^ (K1 - K0) ∣ n then (rawLift x (K0 - x.k)).c (n / (2 : ℤ) ^ (K1 - K0)) else 0) =
           (if (2 : ℤ) ^ (K1 - K0) ∣ n then (rawLift y (K0 - y.k)).c (n / (2 : ℤ) ^ (K1 - K0)) else 0)
    split_ifs with hdvd
    · exact h0 _
    · rfl
  have hx2 : K1 - x.k = (K - x.k) + (K1 - K) := by omega
  have hy2 : K1 - y.k = (K - y.k) + (K1 - K) := by omega
  have hspec := h1 ((2 : ℤ) ^ (K1 - K) * m)
  rw [hx2, hy2, ← rawLift_add_c, ← rawLift_add_c] at hspec
  simp only [rawLift, dvd_mul_right, ↓reduceIte,
    Int.mul_ediv_cancel_left m (two_pow_int_ne_zero (K1 - K))] at hspec
  exact hspec

private lemma rawEquiv_refl {R : Type*} [Field R] (x : RawDyadic R) : rawEquiv x x :=
  ⟨x.k, le_refl _, le_refl _, fun _ => rfl⟩

private lemma rawEquiv_symm {R : Type*} [Field R] {x y : RawDyadic R} (h : rawEquiv x y) :
    rawEquiv y x := by
  rcases h with ⟨K, hx, hy, hK⟩
  exact ⟨K, hy, hx, fun m => (hK m).symm⟩

private lemma rawEquiv_trans {R : Type*} [Field R] {x y z : RawDyadic R}
    (h1 : rawEquiv x y) (h2 : rawEquiv y z) : rawEquiv x z := by
  let K := max (max x.k y.k) z.k
  have hx : x.k ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hy : y.k ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hz : z.k ≤ K := le_max_right _ _
  exact ⟨K, hx, hz, fun m => (rawEquiv_at_any_K h1 hx hy m).trans (rawEquiv_at_any_K h2 hy hz m)⟩

private instance rawSetoid (R : Type*) [Field R] : Setoid (RawDyadic R) where
  r := rawEquiv
  iseqv := ⟨rawEquiv_refl, rawEquiv_symm, rawEquiv_trans⟩

/-- The field `R((t^{1/2^∞}))` of dyadic formal Laurent series over `R`. -/
private def DyadicLaurent (R : Type*) [Field R] := Quotient (rawSetoid R)

private def mkDL {R : Type*} [Field R] (a : RawDyadic R) : DyadicLaurent R :=
  Quotient.mk (rawSetoid R) a

private lemma rawLift_equiv {R : Type*} [Field R] (x : RawDyadic R) (d : ℕ) :
    rawEquiv (rawLift x d) x := by
  refine ⟨x.k + d, le_refl _, Nat.le_add_right x.k d, fun m => ?_⟩
  have hk : (rawLift x d).k = x.k + d := rfl
  rw [hk, Nat.sub_self, Nat.add_sub_cancel_left]
  exact rawLift_zero_d (rawLift x d) m

private def rawZero {R : Type*} [Field R] : RawDyadic R :=
  ⟨0, 0, fun _ => 0, fun _ _ => rfl⟩

private def rawOfR {R : Type*} [Field R] (r : R) : RawDyadic R :=
  ⟨0, 0, fun m => if m = 0 then r else 0, fun _ hm => if_neg (ne_of_lt hm)⟩

private def rawOne {R : Type*} [Field R] : RawDyadic R := rawOfR 1

private def rawEps {R : Type*} [Field R] : RawDyadic R :=
  ⟨0, 1, fun m => if m = 1 then 1 else 0, fun _ hm => if_neg (ne_of_lt hm)⟩

private def rawNeg {R : Type*} [Field R] (x : RawDyadic R) : RawDyadic R where
  k := x.k
  v := x.v
  c := fun m => -(x.c m)
  zero_lt := fun m hm => by rw [x.zero_lt m hm, neg_zero]

private def rawAdd {R : Type*} [Field R] (x y : RawDyadic R) : RawDyadic R :=
  let K := max x.k y.k
  let x' := rawLift x (K - x.k)
  let y' := rawLift y (K - y.k)
  ⟨K, min x'.v y'.v, fun m => x'.c m + y'.c m, fun m hm => by
    have h1 : m < x'.v := lt_of_lt_of_le hm (min_le_left _ _)
    have h2 : m < y'.v := lt_of_lt_of_le hm (min_le_right _ _)
    rw [x'.zero_lt m h1, y'.zero_lt m h2, add_zero]⟩

private lemma rawAdd_lift_c {R : Type*} [Field R] (x y : RawDyadic R) {K : ℕ}
    (hx : x.k ≤ K) (hy : y.k ≤ K) (m : ℤ) :
    (rawLift (rawAdd x y) (K - (rawAdd x y).k)).c m =
    (rawLift x (K - x.k)).c m + (rawLift y (K - y.k)).c m := by
  have hk : (rawAdd x y).k = max x.k y.k := rfl
  have hmax : max x.k y.k ≤ K := max_le hx hy
  have hdx : K - x.k = (max x.k y.k - x.k) + (K - max x.k y.k) := by omega
  have hdy : K - y.k = (max x.k y.k - y.k) + (K - max x.k y.k) := by omega
  rw [hk, hdx, hdy, ← rawLift_add_c, ← rawLift_add_c]
  change (if (2 : ℤ) ^ (K - max x.k y.k) ∣ m then
            (rawLift x (max x.k y.k - x.k)).c (m / (2 : ℤ) ^ (K - max x.k y.k)) +
            (rawLift y (max x.k y.k - y.k)).c (m / (2 : ℤ) ^ (K - max x.k y.k))
          else 0) =
         (if (2 : ℤ) ^ (K - max x.k y.k) ∣ m then
            (rawLift x (max x.k y.k - x.k)).c (m / (2 : ℤ) ^ (K - max x.k y.k)) else 0) +
         (if (2 : ℤ) ^ (K - max x.k y.k) ∣ m then
            (rawLift y (max x.k y.k - y.k)).c (m / (2 : ℤ) ^ (K - max x.k y.k)) else 0)
  split_ifs
  · rfl
  · rw [add_zero]

private lemma rawNeg_lift_c {R : Type*} [Field R] (x : RawDyadic R) (d : ℕ) (m : ℤ) :
    (rawLift (rawNeg x) d).c m = -((rawLift x d).c m) := by
  simp only [rawLift, rawNeg]
  split_ifs
  · rfl
  · rw [neg_zero]

/-- Cauchy product of two functions `f, g : ℤ → R` supported on `[vf, ∞)` and `[vg, ∞)`. -/
private def cauchyProd {R : Type*} [Field R] (vf vg : ℤ) (f g : ℤ → R) (m : ℤ) : R :=
  if m < vf + vg then 0
  else finSum ((m - vf - vg).toNat + 1) (fun i => f (vf + i) * g (m - vf - i))

private lemma cauchyProd_eq_of_le {R : Type*} [Field R]
    {vf1 vf2 vg1 vg2 : ℤ} {f g : ℤ → R}
    (hf1 : vf1 ≤ vf2) (hg1 : vg1 ≤ vg2)
    (hfz : ∀ m < vf2, f m = 0) (hgz : ∀ m < vg2, g m = 0) (m : ℤ) :
    cauchyProd vf1 vg1 f g m = cauchyProd vf2 vg2 f g m := by
  unfold cauchyProd
  by_cases hm2 : m < vf2 + vg2
  · rw [if_pos hm2]
    split_ifs with hm1
    · rfl
    · apply finSum_eq_zero
      intro i _
      by_cases hi : vf1 + (i : ℤ) < vf2
      · rw [hfz _ hi, zero_mul]
      · have hgi : m - vf1 - (i : ℤ) < vg2 := by omega
        rw [hgz _ hgi, mul_zero]
  · have hm1 : ¬ m < vf1 + vg1 := by omega
    rw [if_neg hm1, if_neg hm2]
    let df : ℕ := (vf2 - vf1).toNat
    let dg : ℕ := (vg2 - vg1).toNat
    let N2 : ℕ := (m - vf2 - vg2).toNat + 1
    have hN1 : (m - vf1 - vg1).toNat + 1 = (df + N2) + dg := by omega
    rw [hN1]
    have hstep1 :
        finSum (df + N2) (fun i => f (vf1 + i) * g (m - vf1 - i)) =
        finSum ((df + N2) + dg) (fun i => f (vf1 + i) * g (m - vf1 - i)) := by
      apply finSum_extend_right (Nat.le_add_right _ dg)
      intro i hi _
      have hgi : m - vf1 - (i : ℤ) < vg2 := by omega
      rw [hgz _ hgi, mul_zero]
    rw [← hstep1]
    rw [finSum_extend_left df N2 (fun i => f (vf1 + i) * g (m - vf1 - i))]
    · apply finSum_congr
      intro i _
      have h1 : vf1 + ((df + i : ℕ) : ℤ) = vf2 + (i : ℤ) := by omega
      have h2 : m - vf1 - ((df + i : ℕ) : ℤ) = m - vf2 - (i : ℤ) := by omega
      rw [h1, h2]
    · intro i hi
      have hfi : vf1 + (i : ℤ) < vf2 := by omega
      rw [hfz _ hfi, zero_mul]

private lemma cauchyProd_lift {R : Type*} [Field R] (x y : RawDyadic R) (d : ℕ) (m : ℤ) :
    (if (2 : ℤ) ^ d ∣ m then cauchyProd x.v y.v x.c y.c (m / (2 : ℤ) ^ d) else 0) =
    cauchyProd (rawLift x d).v (rawLift y d).v (rawLift x d).c (rawLift y d).c m := by
  have hd_pos := two_pow_int_pos d
  have hd_ne := two_pow_int_ne_zero d
  let p : ℤ := (2 : ℤ) ^ d
  have hp_pos : 0 < p := hd_pos
  have hp_ne : p ≠ 0 := hd_ne
  unfold cauchyProd
  by_cases hm : m < (rawLift x d).v + (rawLift y d).v
  · rw [if_pos hm]
    by_cases hdvd : p ∣ m
    · rcases hdvd with ⟨q, rfl⟩
      rw [if_pos ⟨q, rfl⟩, Int.mul_ediv_cancel_left q hp_ne]
      have hq : q < x.v + y.v := by
        have hm' : p * q < p * (x.v + y.v) := by
          simpa [rawLift, p, mul_add] using hm
        by_contra hge; push Not at hge
        exact not_lt_of_ge (mul_le_mul_of_nonneg_left hge (le_of_lt hp_pos)) hm'
      rw [if_pos hq]
    · rw [if_neg hdvd]
  · rw [if_neg hm]
    by_cases hdvd : p ∣ m
    · rcases hdvd with ⟨q, rfl⟩
      rw [if_pos ⟨q, rfl⟩, Int.mul_ediv_cancel_left q hp_ne]
      have hq : ¬ q < x.v + y.v := by
        intro hlt
        apply hm
        have : p * q < p * (x.v + y.v) := mul_lt_mul_of_pos_left hlt hp_pos
        simpa [rawLift, p, mul_add] using this
      rw [if_neg hq]
      -- On the RHS, only indices i that are multiples of p.toNat contribute!
      let pn : ℕ := 2 ^ d
      have hpn_pos : 0 < pn := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.one_le_pow d 2 (by decide))
      have hp_eq : (pn : ℤ) = p := by simp [pn, p]
      let N : ℕ := (q - x.v - y.v).toNat
      have hM : (p * q - (rawLift x d).v - (rawLift y d).v).toNat = pn * N := by
        have h1 : p * q - (rawLift x d).v - (rawLift y d).v = (pn : ℤ) * (N : ℤ) := by
          have hnn : (N : ℤ) = q - x.v - y.v := by omega
          rw [hnn, hp_eq]; simp only [rawLift, p, mul_sub]
        rw [h1, ← Nat.cast_mul, Int.toNat_natCast]
      rw [hM]
      -- Induction on N proving sum over i ≤ pn * N of stretched product = sum over j ≤ N of product
      have hsum_stretch : ∀ M : ℕ,
          finSum (M + 1) (fun j => x.c (x.v + j) * y.c (q - x.v - j)) =
          finSum (pn * M + 1) (fun i =>
            (rawLift x d).c ((rawLift x d).v + i) *
            (rawLift y d).c (p * q - (rawLift x d).v - i)) := by
        intro M
        induction M with
        | zero =>
          simp only [Nat.mul_zero, finSum, zero_add, Nat.cast_zero, add_zero, sub_zero]
          simp only [rawLift, p]
          have h1 : p ∣ p * x.v := ⟨x.v, rfl⟩
          have h2 : p ∣ p * q - p * x.v := ⟨q - x.v, (mul_sub p q x.v).symm⟩
          rw [if_pos h1, if_pos h2, Int.mul_ediv_cancel_left x.v hp_ne,
              ← mul_sub, Int.mul_ediv_cancel_left (q - x.v) hp_ne]
        | succ M ih =>
          rw [finSum, ih]
          have hstep : pn * (M + 1) + 1 = (pn * M + 1) + pn := by rw [Nat.mul_succ]; omega
          rw [hstep]
          -- Split off the last block of length pn: only the very last term i = pn * (M + 1) is divisible by pn!
          have hblock :
              finSum ((pn * M + 1) + pn) (fun i =>
                (rawLift x d).c ((rawLift x d).v + i) *
                (rawLift y d).c (p * q - (rawLift x d).v - i)) =
              finSum (pn * M + 1) (fun i =>
                (rawLift x d).c ((rawLift x d).v + i) *
                (rawLift y d).c (p * q - (rawLift x d).v - i)) +
              (rawLift x d).c ((rawLift x d).v + (pn * (M + 1) : ℕ)) *
              (rawLift y d).c (p * q - (rawLift x d).v - (pn * (M + 1) : ℕ)) := by
            have hpred : (pn * M + 1) + pn = ((pn * M + 1) + (pn - 1)) + 1 := by omega
            rw [hpred, finSum]
            have hmid :
                finSum (pn * M + 1) (fun i =>
                  (rawLift x d).c ((rawLift x d).v + i) *
                  (rawLift y d).c (p * q - (rawLift x d).v - i)) =
                finSum ((pn * M + 1) + (pn - 1)) (fun i =>
                  (rawLift x d).c ((rawLift x d).v + i) *
                  (rawLift y d).c (p * q - (rawLift x d).v - i)) := by
              apply finSum_extend_right (Nat.le_add_right _ _)
              intro i hi1 hi2
              have hnd : ¬ p ∣ (rawLift x d).v + (i : ℤ) := by
                intro ⟨r, hr⟩
                have hr' : (i : ℤ) = p * (r - x.v) := by
                  have hrv : (rawLift x d).v = p * x.v := rfl
                  rw [hrv] at hr; rw [mul_sub]; omega
                have hnn : 0 ≤ r - x.v := by
                  by_contra hneg; push Not at hneg
                  have : p * (r - x.v) < 0 := mul_neg_of_pos_of_neg hp_pos hneg
                  omega
                let t : ℕ := (r - x.v).toNat
                have ht_eq : i = pn * t := by
                  have h1 : (i : ℤ) = ((pn * t : ℕ) : ℤ) := by
                    rw [Nat.cast_mul, hp_eq, show (t : ℤ) = r - x.v by omega]; exact hr'
                  exact Int.ofNat.inj h1
                have hlt1 : M < t := by
                  by_contra hle; push Not at hle
                  have : pn * t ≤ pn * M := Nat.mul_le_mul_left pn hle
                  omega
                have hge1 : pn * (M + 1) ≤ pn * t := Nat.mul_le_mul_left pn hlt1
                have hmul_s : pn * (M + 1) = pn * M + pn := Nat.mul_succ pn M
                omega
              change (if p ∣ (rawLift x d).v + (i : ℤ) then _ else 0) * _ = 0
              rw [if_neg hnd, zero_mul]
            rw [← hmid]
            have hidx_eq : (pn * M + 1) + (pn - 1) = pn * (M + 1) := by rw [Nat.mul_succ]; omega
            rw [hidx_eq]
          rw [hblock]; congr 1
          simp only [rawLift, p]
          have h1 : p * x.v + ((pn * (M + 1) : ℕ) : ℤ) = p * (x.v + ((M + 1 : ℕ) : ℤ)) := by
            rw [Nat.cast_mul, hp_eq, mul_add]
          have h2 : p * q - p * x.v - ((pn * (M + 1) : ℕ) : ℤ) = p * (q - x.v - ((M + 1 : ℕ) : ℤ)) := by
            rw [Nat.cast_mul, hp_eq, mul_sub, mul_sub]
          rw [h1, h2, if_pos ⟨_, rfl⟩, if_pos ⟨_, rfl⟩,
              Int.mul_ediv_cancel_left _ hp_ne, Int.mul_ediv_cancel_left _ hp_ne]
      exact hsum_stretch N
    · change (if p ∣ m then _ else 0) = _
      rw [if_neg hdvd]
      symm
      apply finSum_eq_zero
      intro i _
      by_cases h1 : p ∣ (rawLift x d).v + (i : ℤ)
      · have h2 : ¬ p ∣ m - (rawLift x d).v - (i : ℤ) := by
          intro h2'
          apply hdvd
          rcases h1 with ⟨r1, hr1⟩
          rcases h2' with ⟨r2, hr2⟩
          refine ⟨r1 + r2, ?_⟩
          rw [mul_add]; omega
        simp only [rawLift, p] at h2 ⊢
        rw [if_neg h2, mul_zero]
      · simp only [rawLift, p] at h1 ⊢
        rw [if_neg h1, zero_mul]

private def rawMul {R : Type*} [Field R] (x y : RawDyadic R) : RawDyadic R :=
  let K := max x.k y.k
  let x' := rawLift x (K - x.k)
  let y' := rawLift y (K - y.k)
  ⟨K, x'.v + y'.v, cauchyProd x'.v y'.v x'.c y'.c,
   fun m hm => by unfold cauchyProd; exact if_pos hm⟩

private lemma rawMul_lift_c {R : Type*} [Field R] (x y : RawDyadic R) {K : ℕ}
    (hx : x.k ≤ K) (hy : y.k ≤ K) (m : ℤ) :
    (rawLift (rawMul x y) (K - (rawMul x y).k)).c m =
    cauchyProd (rawLift x (K - x.k)).v (rawLift y (K - y.k)).v
      (rawLift x (K - x.k)).c (rawLift y (K - y.k)).c m := by
  have hk : (rawMul x y).k = max x.k y.k := rfl
  have hmax : max x.k y.k ≤ K := max_le hx hy
  let d := K - max x.k y.k
  have hdx : K - x.k = (max x.k y.k - x.k) + d := by omega
  have hdy : K - y.k = (max x.k y.k - y.k) + d := by omega
  rw [hk]
  change (if (2 : ℤ) ^ d ∣ m then
    cauchyProd (rawLift x (max x.k y.k - x.k)).v (rawLift y (max x.k y.k - y.k)).v
      (rawLift x (max x.k y.k - x.k)).c (rawLift y (max x.k y.k - y.k)).c (m / (2 : ℤ) ^ d)
    else 0) = _
  rw [cauchyProd_lift]
  have hvx : (rawLift (rawLift x (max x.k y.k - x.k)) d).v = (rawLift x (K - x.k)).v := by
    simp only [rawLift, hdx, pow_add]; simp only [mul_assoc, mul_left_comm]
  have hvy : (rawLift (rawLift y (max x.k y.k - y.k)) d).v = (rawLift y (K - y.k)).v := by
    simp only [rawLift, hdy, pow_add]; simp only [mul_assoc, mul_left_comm]
  have hcx : (rawLift (rawLift x (max x.k y.k - x.k)) d).c = (rawLift x (K - x.k)).c := by
    funext n; rw [rawLift_add_c, ← hdx]
  have hcy : (rawLift (rawLift y (max x.k y.k - y.k)) d).c = (rawLift y (K - y.k)).c := by
    funext n; rw [rawLift_add_c, ← hdy]
  rw [hvx, hvy, hcx, hcy]

private lemma rawAdd_congr {R : Type*} [Field R] {x1 x2 y1 y2 : RawDyadic R}
    (hx : rawEquiv x1 x2) (hy : rawEquiv y1 y2) :
    rawEquiv (rawAdd x1 y1) (rawAdd x2 y2) := by
  let K := max (max x1.k y1.k) (max x2.k y2.k)
  have hx1 : x1.k ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hy1 : y1.k ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hx2 : x2.k ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hy2 : y2.k ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨K, max_le hx1 hy1, max_le hx2 hy2, fun m => ?_⟩
  rw [rawAdd_lift_c x1 y1 hx1 hy1 m, rawAdd_lift_c x2 y2 hx2 hy2 m,
      rawEquiv_at_any_K hx hx1 hx2 m, rawEquiv_at_any_K hy hy1 hy2 m]

private lemma rawNeg_congr {R : Type*} [Field R] {x1 x2 : RawDyadic R}
    (hx : rawEquiv x1 x2) : rawEquiv (rawNeg x1) (rawNeg x2) := by
  let K := max x1.k x2.k
  refine ⟨K, le_max_left _ _, le_max_right _ _, fun m => ?_⟩
  rw [rawNeg_lift_c, rawNeg_lift_c]
  exact congrArg Neg.neg (rawEquiv_at_any_K hx (le_max_left _ _) (le_max_right _ _) m)

private lemma rawMul_congr {R : Type*} [Field R] {x1 x2 y1 y2 : RawDyadic R}
    (hx : rawEquiv x1 x2) (hy : rawEquiv y1 y2) :
    rawEquiv (rawMul x1 y1) (rawMul x2 y2) := by
  let K := max (max x1.k y1.k) (max x2.k y2.k)
  have hx1 : x1.k ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hy1 : y1.k ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hx2 : x2.k ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hy2 : y2.k ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨K, max_le hx1 hy1, max_le hx2 hy2, fun m => ?_⟩
  rw [rawMul_lift_c x1 y1 hx1 hy1 m, rawMul_lift_c x2 y2 hx2 hy2 m]
  let lx1 := rawLift x1 (K - x1.k)
  let lx2 := rawLift x2 (K - x2.k)
  let ly1 := rawLift y1 (K - y1.k)
  let ly2 := rawLift y2 (K - y2.k)
  have hcx : lx1.c = lx2.c := funext (rawEquiv_at_any_K hx hx1 hx2)
  have hcy : ly1.c = ly2.c := funext (rawEquiv_at_any_K hy hy1 hy2)
  let vx := min lx1.v lx2.v
  let vy := min ly1.v ly2.v
  calc cauchyProd lx1.v ly1.v lx1.c ly1.c m
      = cauchyProd vx vy lx1.c ly1.c m :=
        (cauchyProd_eq_of_le (min_le_left _ _) (min_le_left _ _) lx1.zero_lt ly1.zero_lt m).symm
    _ = cauchyProd vx vy lx2.c ly2.c m := by rw [hcx, hcy]
    _ = cauchyProd lx2.v ly2.v lx2.c ly2.c m :=
        cauchyProd_eq_of_le (min_le_right _ _) (min_le_right _ _) lx2.zero_lt ly2.zero_lt m

private lemma cauchyProd_comm {R : Type*} [Field R] (vx vy : ℤ) (f g : ℤ → R) (m : ℤ) :
    cauchyProd vx vy f g m = cauchyProd vy vx g f m := by
  unfold cauchyProd
  rw [add_comm vx vy]
  split_ifs with hm
  · rfl
  · have hsub : m - vx - vy = m - vy - vx := by omega
    rw [hsub, ← finSum_rev (m - vy - vx).toNat]
    apply finSum_congr
    intro i hi
    have h1 : vx + (((m - vy - vx).toNat - i : ℕ) : ℤ) = m - vy - (i : ℤ) := by omega
    have h2 : m - vx - (((m - vy - vx).toNat - i : ℕ) : ℤ) = vy + (i : ℤ) := by omega
    rw [h1, h2, mul_comm]

private lemma cauchyProd_add_right {R : Type*} [Field R] (vx vy : ℤ) (f g h : ℤ → R) (m : ℤ) :
    cauchyProd vx vy f (fun n => g n + h n) m =
    cauchyProd vx vy f g m + cauchyProd vx vy f h m := by
  unfold cauchyProd
  split_ifs with hm
  · rw [add_zero]
  · rw [← finSum_add]
    apply finSum_congr
    intro i _
    rw [mul_add]

private lemma cauchyProd_assoc {R : Type*} [Field R] (vx vy vz : ℤ) (f g h : ℤ → R) (m : ℤ) :
    cauchyProd (vx + vy) vz (cauchyProd vx vy f g) h m =
    cauchyProd vx (vy + vz) f (cauchyProd vy vz g h) m := by
  unfold cauchyProd
  rw [add_assoc vx vy vz]
  split_ifs with hm
  · rfl
  · let N := (m - vx - vy - vz).toNat
    have h1 : (m - (vx + vy) - vz).toNat = N := by omega
    have h2 : (m - vx - (vy + vz)).toNat = N := by omega
    rw [h1, h2]
    have hlhs :
        finSum (N + 1) (fun i =>
          (if vx + vy + (i : ℤ) < vx + vy then 0
           else finSum ((vx + vy + (i : ℤ) - vx - vy).toNat + 1)
             (fun j => f (vx + j) * g (vx + vy + (i : ℤ) - vx - j))) *
          h (m - (vx + vy) - i)) =
        finSum (N + 1) (fun i =>
          finSum (i + 1) (fun j => f (vx + j) * g (vy + ((i - j : ℕ) : ℤ))) *
          h (vz + ((N - i : ℕ) : ℤ))) := by
      apply finSum_congr
      intro i hi
      have hnot : ¬ vx + vy + (i : ℤ) < vx + vy := by omega
      rw [if_neg hnot]
      have hni : (vx + vy + (i : ℤ) - vx - vy).toNat = i := by omega
      rw [hni]
      have hh : m - (vx + vy) - (i : ℤ) = vz + ((N - i : ℕ) : ℤ) := by omega
      rw [hh]
      congr 1
      apply finSum_congr
      intro j hj
      have hg : vx + vy + (i : ℤ) - vx - (j : ℤ) = vy + ((i - j : ℕ) : ℤ) := by omega
      rw [hg]
    have hrhs :
        finSum (N + 1) (fun j =>
          f (vx + j) *
          (if m - vx - (j : ℤ) < vy + vz then 0
           else finSum ((m - vx - (j : ℤ) - vy - vz).toNat + 1)
             (fun k => g (vy + k) * h (m - vx - (j : ℤ) - vy - k)))) =
        finSum (N + 1) (fun j =>
          f (vx + j) *
          finSum (N - j + 1) (fun k => g (vy + k) * h (vz + ((N - j - k : ℕ) : ℤ)))) := by
      apply finSum_congr
      intro j hj
      have hnot : ¬ m - vx - (j : ℤ) < vy + vz := by omega
      rw [if_neg hnot]
      have hnj : (m - vx - (j : ℤ) - vy - vz).toNat = N - j := by omega
      rw [hnj]
      congr 1
      apply finSum_congr
      intro k hk
      have hh : m - vx - (j : ℤ) - vy - (k : ℤ) = vz + ((N - j - k : ℕ) : ℤ) := by omega
      rw [hh]
    rw [hlhs, hrhs]
    exact finSum_cauchy_assoc N (fun j => f (vx + j)) (fun k => g (vy + k)) (fun l => h (vz + l))

/-- Recursive inverse coefficients for a formal power series `a : ℕ → R` with `a 0 ≠ 0`. -/
private def invCoeff {R : Type*} [Field R] (a : ℕ → R) : ℕ → R
  | 0 => (a 0)⁻¹
  | n + 1 => -((a 0)⁻¹) * finSum (n + 1) (fun i => a (i + 1) * invCoeff a (n - i))

private lemma invCoeff_spec {R : Type*} [Field R] (a : ℕ → R) (ha0 : a 0 ≠ 0) :
    ∀ n : ℕ, finSum (n + 1) (fun i => a i * invCoeff a (n - i)) = if n = 0 then 1 else 0
  | 0 => by
    simp only [finSum, zero_add, Nat.sub_self, invCoeff, ↓reduceIte]
    exact mul_inv_cancel₀ ha0
  | n + 1 => by
    rw [if_neg (Nat.succ_ne_zero n), finSum_shift_zero]
    simp only [Nat.sub_zero, Nat.succ_sub_succ, invCoeff]
    rw [← mul_assoc, mul_neg, mul_inv_cancel₀ ha0, neg_mul, one_mul, neg_add_cancel]

/-- Constructive multiplicative inverse on `RawDyadic R`. -/
private noncomputable def rawInv {R : Type*} [Field R] (x : RawDyadic R) : RawDyadic R :=
  @dite _ (∃ n : ℕ, x.c (x.v + n) ≠ 0) (Classical.propDecidable _)
    (fun h =>
      let n0 := natFind h
      let m0 : ℤ := x.v + n0
      let a : ℕ → R := fun i => x.c (m0 + i)
      let b : ℕ → R := invCoeff a
      ⟨x.k, -m0, fun m => if m < -m0 then 0 else b (m + m0).toNat, fun _ hm => if_pos hm⟩)
    (fun _ => rawZero)

private lemma rawLift_rawOfR_c {R : Type*} [Field R] (r : R) (d : ℕ) (m : ℤ) :
    (rawLift (rawOfR r) d).c m = if m = 0 then r else 0 := by
  dsimp only [rawLift, rawOfR]
  by_cases hm : m = 0
  · subst hm
    simp
  · rw [if_neg hm]
    by_cases hdvd : (2 : ℤ) ^ d ∣ m
    · rcases hdvd with ⟨q, rfl⟩
      rw [if_pos ⟨q, rfl⟩, Int.mul_ediv_cancel_left q (two_pow_int_ne_zero d)]
      exact if_neg (fun hq => hm (by rw [hq, mul_zero]))
    · rw [if_neg hdvd]

private lemma rawMul_inv {R : Type*} [Field R] (x : RawDyadic R) (hne : ¬ rawEquiv x rawZero) :
    rawEquiv (rawMul x (rawInv x)) rawOne := by
  have hex : ∃ n : ℕ, x.c (x.v + n) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    refine ⟨x.k, le_refl _, Nat.zero_le _, fun m => ?_⟩
    rw [Nat.sub_self, rawLift_zero_d]
    have hr0 : (rawLift (rawZero : RawDyadic R) (x.k - (rawZero : RawDyadic R).k)).c m = 0 := by
      simp [rawLift, rawZero]
    rw [hr0]
    by_cases hm : m < x.v
    · exact x.zero_lt m hm
    · have h1 : m = x.v + ((m - x.v).toNat : ℤ) := by omega
      rw [h1]
      exact hall (m - x.v).toNat
  have hinv_eq : rawInv x =
      ⟨x.k, -(x.v + natFind hex),
       fun m => if m < -(x.v + natFind hex) then 0
                else invCoeff (fun i => x.c (x.v + natFind hex + i)) (m + (x.v + natFind hex)).toNat,
       fun _ hm => if_pos hm⟩ := dif_pos hex
  let n0 := natFind hex
  let m0 : ℤ := x.v + n0
  let a : ℕ → R := fun i => x.c (m0 + i)
  have ha0 : a 0 ≠ 0 := by
    simpa [a, m0] using natFind_spec hex
  have hx_lt_m0 : ∀ m < m0, x.c m = 0 := by
    intro m hm
    by_cases hmv : m < x.v
    · exact x.zero_lt m hmv
    · have hlt : (m - x.v).toNat < n0 := by omega
      have h1 : m = x.v + ((m - x.v).toNat : ℤ) := by omega
      rw [h1]
      by_contra hne0
      exact natFind_min hex hlt hne0
  refine ⟨x.k, by simp [rawMul, hinv_eq], Nat.zero_le _, fun m => ?_⟩
  rw [rawMul_lift_c x (rawInv x) (le_refl _) (by simp [hinv_eq]) m]
  simp only [Nat.sub_self]
  have h1 : (rawLift (rawOne : RawDyadic R) (x.k - (rawOne : RawDyadic R).k)).c m = if m = 0 then 1 else 0 :=
    rawLift_rawOfR_c (1 : R) _ m
  rw [h1]
  have hinv_v : (rawLift (rawInv x) (x.k - (rawInv x).k)).v = -m0 := by
    simp [rawLift, hinv_eq, m0, n0]
  have hinv_c : (rawLift (rawInv x) (x.k - (rawInv x).k)).c =
      fun j => if j < -m0 then 0 else invCoeff a (j + m0).toNat := by
    funext j
    have hk : (rawInv x).k = x.k := by simp [hinv_eq]
    rw [hk, Nat.sub_self, rawLift_zero_d, hinv_eq]
  have hx_c : (rawLift x 0).c = x.c := funext (rawLift_zero_d x)
  have hx_v : (rawLift x 0).v = x.v := by simp [rawLift]
  rw [hinv_v, hinv_c, hx_c, hx_v]
  have hshift := cauchyProd_eq_of_le
    (g := fun j => if j < -m0 then 0 else invCoeff a (j + m0).toNat)
    (show x.v ≤ m0 by omega) (le_refl (-m0))
    hx_lt_m0 (fun j hj => if_pos hj) m
  rw [hshift]
  unfold cauchyProd
  rw [add_neg_cancel]
  by_cases hm0 : m < 0
  · rw [if_pos hm0, if_neg (ne_of_lt hm0)]
  · rw [if_neg hm0]
    have hm_nn : (m - m0 - -m0).toNat = m.toNat := by omega
    rw [hm_nn]
    have hspec := invCoeff_spec a ha0 m.toNat
    have hcongr :
        finSum (m.toNat + 1) (fun i => x.c (m0 + i) *
          (if m - m0 - i < -m0 then 0 else invCoeff a (m - m0 - i + m0).toNat)) =
        finSum (m.toNat + 1) (fun i => a i * invCoeff a (m.toNat - i)) := by
      apply finSum_congr
      intro i hi
      have hnot : ¬ m - m0 - (i : ℤ) < -m0 := by omega
      rw [if_neg hnot]
      have hidx : (m - m0 - (i : ℤ) + m0).toNat = m.toNat - i := by omega
      rw [hidx]
    rw [hcongr, hspec]
    by_cases hmz : m = 0
    · subst hmz; simp
    · have hmnz : m.toNat ≠ 0 := by omega
      rw [if_neg hmnz, if_neg hmz]

/-! ### Quotient Operations, `CommRing`, `Field`, `LinearOrder`, `IsOrderedRing` on `DyadicLaurent R` -/

private def dlZero {R : Type*} [Field R] : DyadicLaurent R := Quotient.mk _ rawZero
private def dlOne {R : Type*} [Field R] : DyadicLaurent R := Quotient.mk _ rawOne
private def dlOfR {R : Type*} [Field R] (r : R) : DyadicLaurent R := Quotient.mk _ (rawOfR r)
private def dlEps {R : Type*} [Field R] : DyadicLaurent R := Quotient.mk _ rawEps

private def dlAdd {R : Type*} [Field R] : DyadicLaurent R → DyadicLaurent R → DyadicLaurent R :=
  Quotient.lift₂ (fun x y => Quotient.mk _ (rawAdd x y))
    (fun _ _ _ _ hx hy => Quotient.sound (rawAdd_congr hx hy))

private def dlNeg {R : Type*} [Field R] : DyadicLaurent R → DyadicLaurent R :=
  Quotient.lift (fun x => Quotient.mk _ (rawNeg x))
    (fun _ _ hx => Quotient.sound (rawNeg_congr hx))

private def dlMul {R : Type*} [Field R] : DyadicLaurent R → DyadicLaurent R → DyadicLaurent R :=
  Quotient.lift₂ (fun x y => Quotient.mk _ (rawMul x y))
    (fun _ _ _ _ hx hy => Quotient.sound (rawMul_congr hx hy))

private lemma rawInv_congr {R : Type*} [Field R] {x1 x2 : RawDyadic R}
    (hx : rawEquiv x1 x2) : rawEquiv (rawInv x1) (rawInv x2) := by
  by_cases hz1 : rawEquiv x1 rawZero
  · have hz2 : rawEquiv x2 rawZero := rawEquiv_trans (rawEquiv_symm hx) hz1
    have h1 : rawInv x1 = rawZero := by
      unfold rawInv
      rw [dif_neg]
      rintro ⟨n, hn⟩
      have h0 := rawEquiv_at_any_K hz1 (le_refl x1.k) (Nat.zero_le x1.k) (x1.v + n)
      rw [Nat.sub_self, rawLift_zero_d] at h0
      simp [rawLift, rawZero] at h0
      exact hn h0
    have h2 : rawInv x2 = rawZero := by
      unfold rawInv
      rw [dif_neg]
      rintro ⟨n, hn⟩
      have h0 := rawEquiv_at_any_K hz2 (le_refl x2.k) (Nat.zero_le x2.k) (x2.v + n)
      rw [Nat.sub_self, rawLift_zero_d] at h0
      simp [rawLift, rawZero] at h0
      exact hn h0
    rw [h1, h2]; exact rawEquiv_refl _
  · have hz2 : ¬ rawEquiv x2 rawZero := fun h => hz1 (rawEquiv_trans hx h)
    -- Both are inverses of x1 ≈ x2; prove rawInv x1 ≈ rawInv x2 via multiplication!
    have hm1 := rawMul_inv x1 hz1
    have hm2 := rawMul_inv x2 hz2
    -- Use rawMul associativity/commutativity/one via quotient? Let's prove direct rawMul_one & assoc!
    have hmul_one : ∀ y : RawDyadic R, rawEquiv (rawMul y rawOne) y := by
      intro y
      refine ⟨y.k, by simp [rawMul, rawOne, rawOfR], le_refl _, fun m => ?_⟩
      rw [rawMul_lift_c y rawOne (le_refl _) (Nat.zero_le _) m, Nat.sub_self, rawLift_zero_d]
      have hv1 : (rawLift (rawOne : RawDyadic R) (y.k - (rawOne : RawDyadic R).k)).v = 0 := by simp [rawLift, rawOne, rawOfR]
      have hc1 : (rawLift (rawOne : RawDyadic R) (y.k - (rawOne : RawDyadic R).k)).c = fun j => if j = 0 then 1 else 0 :=
        funext (rawLift_rawOfR_c (1 : R) _)
      rw [hv1, hc1]
      have hvy : (rawLift y 0).v = y.v := by simp [rawLift]
      have hcy : (rawLift y 0).c = y.c := funext (rawLift_zero_d y)
      rw [hvy, hcy]
      unfold cauchyProd
      rw [add_zero]
      by_cases hm : m < y.v
      · rw [if_pos hm, y.zero_lt m hm]
      · rw [if_neg hm]
        have hsub : (m - y.v - 0).toNat = (m - y.v).toNat := by omega
        rw [hsub]
        have hcongr :
            finSum ((m - y.v).toNat + 1) (fun i => y.c (y.v + i) * (if m - y.v - i = 0 then 1 else 0)) =
            finSum ((m - y.v).toNat + 1) (fun i => if i = (m - y.v).toNat then y.c m else 0) := by
          apply finSum_congr
          intro i hi
          by_cases heq : i = (m - y.v).toNat
          · subst heq
            have h1 : m - y.v - ((m - y.v).toNat : ℤ) = 0 := by omega
            have h2 : y.v + ((m - y.v).toNat : ℤ) = m := by omega
            rw [if_pos h1, if_pos rfl, h2, mul_one]
          · have h1 : m - y.v - (i : ℤ) ≠ 0 := by omega
            rw [if_neg h1, if_neg heq, mul_zero]
        rw [hcongr, finSum_single _ _ (Nat.lt_succ_self _)]
    have hmul_comm : ∀ a b : RawDyadic R, rawEquiv (rawMul a b) (rawMul b a) := by
      intro a b
      let K := max a.k b.k
      refine ⟨K, by simp [rawMul, K], by simp [rawMul, K, max_comm], fun m => ?_⟩
      rw [rawMul_lift_c a b (le_max_left _ _) (le_max_right _ _) m,
          rawMul_lift_c b a (le_max_right _ _) (le_max_left _ _) m]
      exact cauchyProd_comm _ _ _ _ m
    have hmul_assoc : ∀ a b c : RawDyadic R,
        rawEquiv (rawMul (rawMul a b) c) (rawMul a (rawMul b c)) := by
      intro a b c
      let K := max (max a.k b.k) c.k
      have ha : a.k ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
      have hb : b.k ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
      have hc : c.k ≤ K := le_max_right _ _
      have hab : (rawMul a b).k ≤ K := max_le ha hb
      have hbc : (rawMul b c).k ≤ K := max_le hb hc
      refine ⟨K, max_le hab hc, max_le ha hbc, fun m => ?_⟩
      rw [rawMul_lift_c (rawMul a b) c hab hc m, rawMul_lift_c a (rawMul b c) ha hbc m]
      let la := rawLift a (K - a.k)
      let lb := rawLift b (K - b.k)
      let lc := rawLift c (K - c.k)
      have hab_c : (rawLift (rawMul a b) (K - (rawMul a b).k)).c = cauchyProd la.v lb.v la.c lb.c :=
        funext (rawMul_lift_c a b ha hb)
      have hbc_c : (rawLift (rawMul b c) (K - (rawMul b c).k)).c = cauchyProd lb.v lc.v lb.c lc.c :=
        funext (rawMul_lift_c b c hb hc)
      have hab_v : (rawLift (rawMul a b) (K - (rawMul a b).k)).v = la.v + lb.v := by
        have h1 : K - a.k = (max a.k b.k - a.k) + (K - max a.k b.k) := by omega
        have h2 : K - b.k = (max a.k b.k - b.k) + (K - max a.k b.k) := by omega
        simp only [rawLift, rawMul, la, lb, h1, h2, pow_add, mul_add]
        simp only [mul_assoc, mul_left_comm]
      have hbc_v : (rawLift (rawMul b c) (K - (rawMul b c).k)).v = lb.v + lc.v := by
        have h1 : K - b.k = (max b.k c.k - b.k) + (K - max b.k c.k) := by omega
        have h2 : K - c.k = (max b.k c.k - c.k) + (K - max b.k c.k) := by omega
        simp only [rawLift, rawMul, lb, lc, h1, h2, pow_add, mul_add]
        simp only [mul_assoc, mul_left_comm]
      rw [hab_v, hab_c, hbc_v, hbc_c]
      exact cauchyProd_assoc la.v lb.v lc.v la.c lb.c lc.c m
    calc rawInv x1
        ≈ rawMul (rawInv x1) rawOne := rawEquiv_symm (hmul_one _)
      _ ≈ rawMul (rawInv x1) (rawMul x2 (rawInv x2)) :=
          rawMul_congr (rawEquiv_refl _) (rawEquiv_symm hm2)
      _ ≈ rawMul (rawMul (rawInv x1) x2) (rawInv x2) := rawEquiv_symm (hmul_assoc _ _ _)
      _ ≈ rawMul (rawMul x1 (rawInv x1)) (rawInv x2) :=
          rawMul_congr (rawEquiv_trans (hmul_comm _ _) (rawMul_congr (rawEquiv_symm hx) (rawEquiv_refl _)))
            (rawEquiv_refl _)
      _ ≈ rawMul rawOne (rawInv x2) := rawMul_congr hm1 (rawEquiv_refl _)
      _ ≈ rawInv x2 := rawEquiv_trans (hmul_comm _ _) (hmul_one _)

private noncomputable def dlInv {R : Type*} [Field R] : DyadicLaurent R → DyadicLaurent R :=
  Quotient.lift (fun x => Quotient.mk _ (rawInv x))
    (fun _ _ hx => Quotient.sound (rawInv_congr hx))

private lemma dl_add_assoc {R : Type*} [Field R] (x y z : DyadicLaurent R) :
    dlAdd (dlAdd x y) z = dlAdd x (dlAdd y z) := by
  refine Quotient.inductionOn₃ x y z fun a b c => Quotient.sound ?_
  let K := max (max a.k b.k) c.k
  have ha : a.k ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hb : b.k ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hc : c.k ≤ K := le_max_right _ _
  refine ⟨K, max_le (max_le ha hb) hc, max_le ha (max_le hb hc), fun m => ?_⟩
  rw [rawAdd_lift_c (rawAdd a b) c (max_le ha hb) hc m,
      rawAdd_lift_c a b ha hb m,
      rawAdd_lift_c a (rawAdd b c) ha (max_le hb hc) m,
      rawAdd_lift_c b c hb hc m, add_assoc]

private lemma dl_add_comm {R : Type*} [Field R] (x y : DyadicLaurent R) :
    dlAdd x y = dlAdd y x := by
  refine Quotient.inductionOn₂ x y fun a b => Quotient.sound ?_
  let K := max a.k b.k
  refine ⟨K, by simp [rawAdd, K], by simp [rawAdd, K, max_comm], fun m => ?_⟩
  rw [rawAdd_lift_c a b (le_max_left _ _) (le_max_right _ _) m,
      rawAdd_lift_c b a (le_max_right _ _) (le_max_left _ _) m, add_comm]

private lemma dl_zero_add {R : Type*} [Field R] (x : DyadicLaurent R) :
    dlAdd dlZero x = x := by
  refine Quotient.inductionOn x fun a => Quotient.sound ?_
  refine ⟨a.k, by simp [rawAdd, rawZero], le_refl _, fun m => ?_⟩
  rw [rawAdd_lift_c rawZero a (Nat.zero_le _) (le_refl _) m]
  have h0 : (rawLift (rawZero : RawDyadic R) (a.k - (rawZero : RawDyadic R).k)).c m = 0 := by simp [rawLift, rawZero]
  rw [h0, zero_add]

private lemma dl_neg_add_cancel {R : Type*} [Field R] (x : DyadicLaurent R) :
    dlAdd (dlNeg x) x = dlZero := by
  refine Quotient.inductionOn x fun a => Quotient.sound ?_
  refine ⟨a.k, by simp [rawAdd, rawNeg], Nat.zero_le _, fun m => ?_⟩
  have hk : (rawNeg a).k = a.k := rfl
  rw [rawAdd_lift_c (rawNeg a) a (le_of_eq hk) (le_refl _) m, rawNeg_lift_c, hk, neg_add_cancel]
  simp [rawLift, rawZero]

private lemma dl_mul_comm {R : Type*} [Field R] (x y : DyadicLaurent R) :
    dlMul x y = dlMul y x := by
  refine Quotient.inductionOn₂ x y fun a b => Quotient.sound ?_
  let K := max a.k b.k
  refine ⟨K, by simp [rawMul, K], by simp [rawMul, K, max_comm], fun m => ?_⟩
  rw [rawMul_lift_c a b (le_max_left _ _) (le_max_right _ _) m,
      rawMul_lift_c b a (le_max_right _ _) (le_max_left _ _) m]
  exact cauchyProd_comm _ _ _ _ m

private lemma dl_mul_assoc {R : Type*} [Field R] (x y z : DyadicLaurent R) :
    dlMul (dlMul x y) z = dlMul x (dlMul y z) := by
  refine Quotient.inductionOn₃ x y z fun a b c => Quotient.sound ?_
  let K := max (max a.k b.k) c.k
  have ha : a.k ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hb : b.k ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hc : c.k ≤ K := le_max_right _ _
  have hab : (rawMul a b).k ≤ K := max_le ha hb
  have hbc : (rawMul b c).k ≤ K := max_le hb hc
  refine ⟨K, max_le hab hc, max_le ha hbc, fun m => ?_⟩
  rw [rawMul_lift_c (rawMul a b) c hab hc m, rawMul_lift_c a (rawMul b c) ha hbc m]
  let la := rawLift a (K - a.k)
  let lb := rawLift b (K - b.k)
  let lc := rawLift c (K - c.k)
  have hab_c : (rawLift (rawMul a b) (K - (rawMul a b).k)).c = cauchyProd la.v lb.v la.c lb.c :=
    funext (rawMul_lift_c a b ha hb)
  have hbc_c : (rawLift (rawMul b c) (K - (rawMul b c).k)).c = cauchyProd lb.v lc.v lb.c lc.c :=
    funext (rawMul_lift_c b c hb hc)
  have hab_v : (rawLift (rawMul a b) (K - (rawMul a b).k)).v = la.v + lb.v := by
    have h1 : K - a.k = (max a.k b.k - a.k) + (K - max a.k b.k) := by omega
    have h2 : K - b.k = (max a.k b.k - b.k) + (K - max a.k b.k) := by omega
    simp only [rawLift, rawMul, la, lb, h1, h2, pow_add, mul_add]
    simp only [mul_assoc, mul_left_comm]
  have hbc_v : (rawLift (rawMul b c) (K - (rawMul b c).k)).v = lb.v + lc.v := by
    have h1 : K - b.k = (max b.k c.k - b.k) + (K - max b.k c.k) := by omega
    have h2 : K - c.k = (max b.k c.k - c.k) + (K - max b.k c.k) := by omega
    simp only [rawLift, rawMul, lb, lc, h1, h2, pow_add, mul_add]
    simp only [mul_assoc, mul_left_comm]
  rw [hab_v, hab_c, hbc_v, hbc_c]
  exact cauchyProd_assoc la.v lb.v lc.v la.c lb.c lc.c m

private lemma dl_mul_one {R : Type*} [Field R] (x : DyadicLaurent R) :
    dlMul x dlOne = x := by
  refine Quotient.inductionOn x fun y => Quotient.sound ?_
  refine ⟨y.k, by simp [rawMul, rawOne, rawOfR], le_refl _, fun m => ?_⟩
  rw [rawMul_lift_c y rawOne (le_refl _) (Nat.zero_le _) m, Nat.sub_self, rawLift_zero_d]
  have hv1 : (rawLift (rawOne : RawDyadic R) (y.k - (rawOne : RawDyadic R).k)).v = 0 := by simp [rawLift, rawOne, rawOfR]
  have hc1 : (rawLift (rawOne : RawDyadic R) (y.k - (rawOne : RawDyadic R).k)).c = fun j => if j = 0 then 1 else 0 :=
    funext (rawLift_rawOfR_c (1 : R) _)
  rw [hv1, hc1]
  have hvy : (rawLift y 0).v = y.v := by simp [rawLift]
  have hcy : (rawLift y 0).c = y.c := funext (rawLift_zero_d y)
  rw [hvy, hcy]
  unfold cauchyProd
  rw [add_zero]
  by_cases hm : m < y.v
  · rw [if_pos hm, y.zero_lt m hm]
  · rw [if_neg hm]
    have hsub : (m - y.v - 0).toNat = (m - y.v).toNat := by omega
    rw [hsub]
    have hcongr :
        finSum ((m - y.v).toNat + 1) (fun i => y.c (y.v + i) * (if m - y.v - i = 0 then 1 else 0)) =
        finSum ((m - y.v).toNat + 1) (fun i => if i = (m - y.v).toNat then y.c m else 0) := by
      apply finSum_congr
      intro i hi
      by_cases heq : i = (m - y.v).toNat
      · subst heq
        have h1 : m - y.v - ((m - y.v).toNat : ℤ) = 0 := by omega
        have h2 : y.v + ((m - y.v).toNat : ℤ) = m := by omega
        rw [if_pos h1, if_pos rfl, h2, mul_one]
      · have h1 : m - y.v - (i : ℤ) ≠ 0 := by omega
        rw [if_neg h1, if_neg heq, mul_zero]
    rw [hcongr, finSum_single _ _ (Nat.lt_succ_self _)]

private lemma dl_left_distrib {R : Type*} [Field R] (x y z : DyadicLaurent R) :
    dlMul x (dlAdd y z) = dlAdd (dlMul x y) (dlMul x z) := by
  refine Quotient.inductionOn₃ x y z fun a b c => Quotient.sound ?_
  let K := max (max a.k b.k) c.k
  have ha : a.k ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hb : b.k ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hc : c.k ≤ K := le_max_right _ _
  have hbc : (rawAdd b c).k ≤ K := max_le hb hc
  have hab : (rawMul a b).k ≤ K := max_le ha hb
  have hac : (rawMul a c).k ≤ K := max_le ha hc
  refine ⟨K, max_le ha hbc, max_le hab hac, fun m => ?_⟩
  rw [rawMul_lift_c a (rawAdd b c) ha hbc m,
      rawAdd_lift_c (rawMul a b) (rawMul a c) hab hac m,
      rawMul_lift_c a b ha hb m,
      rawMul_lift_c a c ha hc m]
  let la := rawLift a (K - a.k)
  let lb := rawLift b (K - b.k)
  let lc := rawLift c (K - c.k)
  let lbc := rawLift (rawAdd b c) (K - (rawAdd b c).k)
  have hlbc_c : lbc.c = fun n => lb.c n + lc.c n := funext (rawAdd_lift_c b c hb hc)
  let vbc := min lbc.v (min lb.v lc.v)
  have h1 : cauchyProd la.v lbc.v la.c lbc.c m = cauchyProd la.v vbc la.c (fun n => lb.c n + lc.c n) m := by
    rw [← hlbc_c]
    exact (cauchyProd_eq_of_le (le_refl _) (min_le_left _ _) la.zero_lt lbc.zero_lt m).symm
  have h2 : cauchyProd la.v lb.v la.c lb.c m = cauchyProd la.v vbc la.c lb.c m :=
    (cauchyProd_eq_of_le (le_refl _) (le_trans (min_le_right _ _) (min_le_left _ _))
      la.zero_lt lb.zero_lt m).symm
  have h3 : cauchyProd la.v lc.v la.c lc.c m = cauchyProd la.v vbc la.c lc.c m :=
    (cauchyProd_eq_of_le (le_refl _) (le_trans (min_le_right _ _) (min_le_right _ _))
      la.zero_lt lc.zero_lt m).symm
  rw [h1, h2, h3]
  exact cauchyProd_add_right la.v vbc la.c lb.c lc.c m

private lemma dl_zero_ne_one {R : Type*} [Field R] : (dlZero : DyadicLaurent R) ≠ dlOne := by
  intro h
  have heq := Quotient.exact h
  have h0 := rawEquiv_at_any_K heq (le_refl 0) (le_refl 0) 0
  simp [rawLift, rawZero, rawOne, rawOfR] at h0

private lemma dl_mul_inv_cancel {R : Type*} [Field R] (x : DyadicLaurent R) (hx : x ≠ dlZero) :
    dlMul x (dlInv x) = dlOne := by
  refine Quotient.inductionOn x (fun a ha => ?_) hx
  have hne : ¬ rawEquiv a rawZero := fun h => ha (Quotient.sound h)
  exact Quotient.sound (rawMul_inv a hne)

private lemma dl_inv_zero {R : Type*} [Field R] : dlInv (dlZero : DyadicLaurent R) = dlZero := by
  apply Quotient.sound
  have h : rawInv (rawZero : RawDyadic R) = rawZero := by
    unfold rawInv; rw [dif_neg]; simp [rawZero]
  rw [h]; exact rawEquiv_refl _

private instance dlZeroInst (R : Type*) [Field R] : Zero (DyadicLaurent R) := ⟨dlZero⟩
private instance dlOneInst (R : Type*) [Field R] : One (DyadicLaurent R) := ⟨dlOne⟩
private instance dlAddInst (R : Type*) [Field R] : Add (DyadicLaurent R) := ⟨dlAdd⟩
private instance dlNegInst (R : Type*) [Field R] : Neg (DyadicLaurent R) := ⟨dlNeg⟩
private instance dlMulInst (R : Type*) [Field R] : Mul (DyadicLaurent R) := ⟨dlMul⟩

private lemma dl_mul_zero_aux {R : Type*} [Field R] (a : DyadicLaurent R) :
    dlMul a dlZero = dlZero := by
  have h := dl_left_distrib a dlZero dlZero
  rw [dl_zero_add] at h
  have h2 : dlAdd (dlMul a dlZero) (dlMul a dlZero) = dlAdd (dlMul a dlZero) dlZero := by
    rw [← h, dl_add_comm, dl_zero_add]
  have h3 : dlAdd (dlNeg (dlMul a dlZero)) (dlAdd (dlMul a dlZero) (dlMul a dlZero)) =
      dlAdd (dlNeg (dlMul a dlZero)) (dlAdd (dlMul a dlZero) dlZero) := congrArg _ h2
  rw [← dl_add_assoc, ← dl_add_assoc, dl_neg_add_cancel, dl_zero_add, dl_zero_add] at h3
  exact h3

private noncomputable instance dlCommRing (R : Type*) [Field R] : CommRing (DyadicLaurent R) where
  add := dlAdd
  add_assoc := dl_add_assoc
  zero := dlZero
  zero_add := dl_zero_add
  add_zero := fun x => (dl_add_comm x dlZero).trans (dl_zero_add x)
  nsmul := nsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  neg := dlNeg
  zsmul := zsmulRec
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  neg_add_cancel := dl_neg_add_cancel
  add_comm := dl_add_comm
  mul := dlMul
  left_distrib := dl_left_distrib
  right_distrib := fun a b c => by
    change dlMul (dlAdd a b) c = dlAdd (dlMul a c) (dlMul b c)
    rw [dl_mul_comm, dl_left_distrib, dl_mul_comm, dl_mul_comm c]
  zero_mul := fun a => (dl_mul_comm dlZero a).trans (dl_mul_zero_aux a)
  mul_zero := dl_mul_zero_aux
  mul_assoc := dl_mul_assoc
  one := dlOne
  one_mul := fun x => (dl_mul_comm dlOne x).trans (dl_mul_one x)
  mul_one := dl_mul_one
  mul_comm := dl_mul_comm

private noncomputable instance dlField (R : Type*) [Field R] : Field (DyadicLaurent R) where
  exists_pair_ne := ⟨dlZero, dlOne, dl_zero_ne_one⟩
  inv := dlInv
  mul_inv_cancel := dl_mul_inv_cancel
  inv_zero := dl_inv_zero
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

/-! ### Order Structure on `DyadicLaurent R` -/

private def rawPos {R : Type*} [Field R] [LinearOrder R] [IsOrderedRing R]
    (x : RawDyadic R) : Prop :=
  ∃ m : ℤ, (∀ j < m, x.c j = 0) ∧ 0 < x.c m

private lemma rawPos_lift_iff {R : Type*} [Field R] [LinearOrder R] [IsOrderedRing R]
    (x : RawDyadic R) (d : ℕ) : rawPos (rawLift x d) ↔ rawPos x := by
  have hd_pos := two_pow_int_pos d
  have hd_ne := two_pow_int_ne_zero d
  constructor
  · rintro ⟨m, hlt, hpos⟩
    simp only [rawLift] at hpos
    by_cases hdvd : (2 : ℤ) ^ d ∣ m
    · rw [if_pos hdvd] at hpos
      rcases hdvd with ⟨q, rfl⟩
      rw [Int.mul_ediv_cancel_left q hd_ne] at hpos
      refine ⟨q, fun j hj => ?_, hpos⟩
      have h1 := hlt ((2 : ℤ) ^ d * j) (mul_lt_mul_of_pos_left hj hd_pos)
      simpa [rawLift, Int.mul_ediv_cancel_left j hd_ne] using h1
    · rw [if_neg hdvd] at hpos
      exact absurd hpos (lt_irrefl 0)
  · rintro ⟨q, hlt, hpos⟩
    refine ⟨(2 : ℤ) ^ d * q, fun j hj => ?_, ?_⟩
    · simp only [rawLift]
      split_ifs with hdvd
      · rcases hdvd with ⟨r, rfl⟩
        rw [Int.mul_ediv_cancel_left r hd_ne]
        apply hlt
        by_contra hge; push Not at hge
        exact not_lt_of_ge (mul_le_mul_of_nonneg_left hge (le_of_lt hd_pos)) hj
      · rfl
    · simpa [rawLift, Int.mul_ediv_cancel_left q hd_ne] using hpos

private lemma rawPos_congr {R : Type*} [Field R] [LinearOrder R] [IsOrderedRing R]
    {x y : RawDyadic R} (h : rawEquiv x y) : rawPos x ↔ rawPos y := by
  let K := max x.k y.k
  rw [← rawPos_lift_iff x (K - x.k), ← rawPos_lift_iff y (K - y.k)]
  have hc : (rawLift x (K - x.k)).c = (rawLift y (K - y.k)).c :=
    funext (rawEquiv_at_any_K h (le_max_left _ _) (le_max_right _ _))
  simp only [rawPos, hc]

private def dlPos {R : Type*} [Field R] [LinearOrder R] [IsOrderedRing R] :
    DyadicLaurent R → Prop :=
  Quotient.lift rawPos (fun _ _ h => propext (rawPos_congr h))

private lemma dlPos_add {R : Type*} [Field R] [LinearOrder R] [IsOrderedRing R]
    {x y : DyadicLaurent R} (hx : dlPos x) (hy : dlPos y) : dlPos (x + y) := by
  refine Quotient.inductionOn₂ x y (fun a b ha hb => ?_) hx hy
  let K := max a.k b.k
  have ha' : rawPos (rawLift a (K - a.k)) := (rawPos_lift_iff a _).mpr ha
  have hb' : rawPos (rawLift b (K - b.k)) := (rawPos_lift_iff b _).mpr hb
  rcases ha' with ⟨m1, hm1_lt, hm1_pos⟩
  rcases hb' with ⟨m2, hm2_lt, hm2_pos⟩
  rcases lt_trichotomy m1 m2 with hlt | rfl | hgt
  · refine ⟨m1, fun j hj => ?_, ?_⟩
    · show (rawLift a (K - a.k)).c j + (rawLift b (K - b.k)).c j = 0
      rw [hm1_lt j hj, hm2_lt j (lt_trans hj hlt), add_zero]
    · show 0 < (rawLift a (K - a.k)).c m1 + (rawLift b (K - b.k)).c m1
      rw [hm2_lt m1 hlt, add_zero]; exact hm1_pos
  · refine ⟨m1, fun j hj => ?_, ?_⟩
    · show (rawLift a (K - a.k)).c j + (rawLift b (K - b.k)).c j = 0
      rw [hm1_lt j hj, hm2_lt j hj, add_zero]
    · show 0 < (rawLift a (K - a.k)).c m1 + (rawLift b (K - b.k)).c m1
      exact add_pos hm1_pos hm2_pos
  · refine ⟨m2, fun j hj => ?_, ?_⟩
    · show (rawLift a (K - a.k)).c j + (rawLift b (K - b.k)).c j = 0
      rw [hm1_lt j (lt_trans hj hgt), hm2_lt j hj, add_zero]
    · show 0 < (rawLift a (K - a.k)).c m2 + (rawLift b (K - b.k)).c m2
      rw [hm1_lt m2 hgt, zero_add]; exact hm2_pos

private lemma dlPos_mul {R : Type*} [Field R] [LinearOrder R] [IsOrderedRing R]
    {x y : DyadicLaurent R} (hx : dlPos x) (hy : dlPos y) : dlPos (x * y) := by
  refine Quotient.inductionOn₂ x y (fun a b ha hb => ?_) hx hy
  let K := max a.k b.k
  let la := rawLift a (K - a.k)
  let lb := rawLift b (K - b.k)
  have ha' : rawPos la := (rawPos_lift_iff a _).mpr ha
  have hb' : rawPos lb := (rawPos_lift_iff b _).mpr hb
  rcases ha' with ⟨m1, hm1_lt, hm1_pos⟩
  rcases hb' with ⟨m2, hm2_lt, hm2_pos⟩
  have hv1 : la.v ≤ m1 := by
    by_contra hlt; push Not at hlt
    exact ne_of_gt hm1_pos (la.zero_lt m1 hlt)
  have hv2 : lb.v ≤ m2 := by
    by_contra hlt; push Not at hlt
    exact ne_of_gt hm2_pos (lb.zero_lt m2 hlt)
  refine ⟨m1 + m2, fun j hj => ?_, ?_⟩
  · show cauchyProd la.v lb.v la.c lb.c j = 0
    rw [cauchyProd_eq_of_le hv1 hv2 hm1_lt hm2_lt j]
    unfold cauchyProd; exact if_pos hj
  · show 0 < cauchyProd la.v lb.v la.c lb.c (m1 + m2)
    rw [cauchyProd_eq_of_le hv1 hv2 hm1_lt hm2_lt (m1 + m2)]
    unfold cauchyProd
    rw [if_neg (lt_irrefl _)]
    have h0 : (m1 + m2 - m1 - m2).toNat = 0 := by omega
    rw [h0]
    simp only [finSum, zero_add, Nat.cast_zero, add_zero, sub_zero, add_sub_cancel_left]
    exact mul_pos hm1_pos hm2_pos

private lemma dlPos_not_zero {R : Type*} [Field R] [LinearOrder R] [IsOrderedRing R] :
    ¬ dlPos (0 : DyadicLaurent R) := by
  rintro ⟨m, _, hpos⟩
  exact lt_irrefl 0 hpos

private lemma dlPos_not_both {R : Type*} [Field R] [LinearOrder R] [IsOrderedRing R]
    (x : DyadicLaurent R) : ¬ (dlPos x ∧ dlPos (-x)) := by
  rintro ⟨h1, h2⟩
  have hsum := dlPos_add h1 h2
  rw [add_neg_cancel] at hsum
  exact dlPos_not_zero hsum

private lemma dlPos_trichotomy {R : Type*} [Field R] [LinearOrder R] [IsOrderedRing R]
    (x : DyadicLaurent R) : dlPos x ∨ x = 0 ∨ dlPos (-x) := by
  refine Quotient.inductionOn x fun a => ?_
  by_cases hex : ∃ n : ℕ, a.c (a.v + n) ≠ 0
  · let n0 := natFind hex
    let m0 : ℤ := a.v + n0
    have hne : a.c m0 ≠ 0 := natFind_spec hex
    have hlt : ∀ j < m0, a.c j = 0 := by
      intro j hj
      by_cases hjv : j < a.v
      · exact a.zero_lt j hjv
      · have h1 : j = a.v + ((j - a.v).toNat : ℤ) := by omega
        rw [h1]
        by_contra hc
        exact natFind_min hex (show (j - a.v).toNat < n0 by omega) hc
    rcases lt_trichotomy (a.c m0) 0 with hneg | hz | hpos
    · right; right
      exact ⟨m0, fun j hj => by show -(a.c j) = 0; rw [hlt j hj, neg_zero], neg_pos.mpr hneg⟩
    · exact absurd hz hne
    · left
      exact ⟨m0, hlt, hpos⟩
  · right; left
    push Not at hex
    apply Quotient.sound
    refine ⟨a.k, le_refl _, Nat.zero_le _, fun m => ?_⟩
    rw [Nat.sub_self, rawLift_zero_d]
    have h0 : (rawLift (rawZero : RawDyadic R) (a.k - (rawZero : RawDyadic R).k)).c m = 0 := by simp [rawLift, rawZero]
    rw [h0]
    by_cases hmv : m < a.v
    · exact a.zero_lt m hmv
    · have h1 : m = a.v + ((m - a.v).toNat : ℤ) := by omega
      rw [h1]; exact hex _

private noncomputable instance dlLinearOrder (R : Type*)
    [Field R] [LinearOrder R] [IsOrderedRing R] : LinearOrder (DyadicLaurent R) where
  le x y := x = y ∨ dlPos (y - x)
  lt x y := dlPos (y - x)
  le_refl x := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | h1
    · exact hyz
    · rcases hyz with rfl | h2
      · exact Or.inr h1
      · right
        have heq : z - x = (y - x) + (z - y) := by
          rw [add_comm, sub_add_sub_cancel]
        rw [heq]; exact dlPos_add h1 h2
  lt_iff_le_not_ge x y := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | h2)
      · rw [sub_self] at h; exact dlPos_not_zero h
      · have hneg : -(y - x) = x - y := neg_sub y x
        exact dlPos_not_both (y - x) ⟨h, hneg.symm ▸ h2⟩
    · rintro ⟨rfl | h, hnot⟩
      · exact absurd (Or.inl rfl) hnot
      · exact h
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | h1
    · rfl
    · rcases hyx with rfl | h2
      · rfl
      · exfalso
        have hneg : -(y - x) = x - y := neg_sub y x
        exact dlPos_not_both (y - x) ⟨h1, hneg.symm ▸ h2⟩
  le_total x y := by
    rcases dlPos_trichotomy (y - x) with hpos | hz | hneg
    · exact Or.inl (Or.inr hpos)
    · exact Or.inl (Or.inl (sub_eq_zero.mp hz).symm)
    · rw [neg_sub] at hneg
      exact Or.inr (Or.inr hneg)
  toDecidableLE := Classical.decRel _

private instance dlIsOrderedRing (R : Type*)
    [Field R] [LinearOrder R] [IsOrderedRing R] : IsOrderedRing (DyadicLaurent R) where
  add_le_add_left a b hab c := by
    rcases hab with rfl | hpos
    · exact Or.inl rfl
    · right
      rwa [add_sub_add_right_eq_sub]
  zero_le_one := by
    right
    rw [sub_zero]
    exact ⟨0, fun j hj => if_neg (ne_of_lt hj), by simp [rawOne, rawOfR, zero_lt_one]⟩
  mul_le_mul_of_nonneg_left a ha b c hbc := by
    rcases ha with h0 | ha_pos
    · exact Or.inl (by rw [← h0, zero_mul, zero_mul])
    · rcases hbc with rfl | hbc_pos
      · exact Or.inl rfl
      · right
        rw [sub_zero] at ha_pos
        rw [← mul_sub]
        exact dlPos_mul ha_pos hbc_pos
  mul_le_mul_of_nonneg_right a ha b c hbc := by
    rcases ha with h0 | ha_pos
    · exact Or.inl (by rw [← h0, mul_zero, mul_zero])
    · rcases hbc with rfl | hbc_pos
      · exact Or.inl rfl
      · right
        rw [sub_zero] at ha_pos
        rw [← sub_mul]
        exact dlPos_mul hbc_pos ha_pos

/-! ### Constructive Square Roots: `DyadicLaurent R` is Euclidean -/

private def finSumLt {R : Type*} [Field R] : (n : ℕ) → (∀ i, i < n → R) → R
  | 0, _ => 0
  | n + 1, f => finSumLt n (fun i hi => f i (Nat.lt_succ_of_lt hi)) + f n (Nat.lt_succ_self n)

private lemma finSumLt_eq_finSum {R : Type*} [Field R] (n : ℕ) (g : ℕ → R) :
    finSumLt n (fun i _ => g i) = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSumLt, finSum, ih]

private def sqrtCoeff {R : Type*} [Field R] (r : R) (a : ℕ → R) : ℕ → R
  | 0 => r
  | n + 1 =>
    (2 * r)⁻¹ * (a (n + 1) - finSumLt n (fun i hi =>
      have : i + 1 < n + 1 := Nat.succ_lt_succ hi
      have : n - i < n + 1 := Nat.lt_succ_of_le (Nat.sub_le n i)
      sqrtCoeff r a (i + 1) * sqrtCoeff r a (n - i)))

private lemma sqrtCoeff_succ {R : Type*} [Field R] (r : R) (a : ℕ → R) (n : ℕ) :
    sqrtCoeff r a (n + 1) =
      (2 * r)⁻¹ * (a (n + 1) - finSum n (fun i => sqrtCoeff r a (i + 1) * sqrtCoeff r a (n - i))) := by
  rw [sqrtCoeff, finSumLt_eq_finSum]

private lemma sqrtCoeff_spec {R : Type*} [Field R] [LinearOrder R] [IsOrderedRing R]
    (r : R) (hr : 0 < r) (a : ℕ → R) (ha0 : r * r = a 0) :
    ∀ n : ℕ, finSum (n + 1) (fun i => sqrtCoeff r a i * sqrtCoeff r a (n - i)) = a n
  | 0 => by simp [finSum, sqrtCoeff, ha0]
  | n + 1 => by
    rw [finSum_shift_zero, finSum]
    simp only [Nat.sub_zero, Nat.succ_sub_succ, Nat.sub_self]
    have h0 : sqrtCoeff r a 0 = r := by rw [sqrtCoeff]
    rw [h0, sqrtCoeff_succ]
    have h2r : 2 * r ≠ 0 := ne_of_gt (mul_pos two_pos' hr)
    let S := finSum n (fun i => sqrtCoeff r a (i + 1) * sqrtCoeff r a (n - i))
    let b := (2 * r)⁻¹ * (a (n + 1) - S)
    have hsum : r * b + (S + b * r) = (2 * r) * b + S := by
      rw [two_mul, add_mul, mul_comm b r]
      simp only [add_left_comm, add_comm]
    change r * b + (S + b * r) = a (n + 1)
    rw [hsum]
    dsimp only [b]
    rw [← mul_assoc, mul_inv_cancel₀ h2r, one_mul, sub_add_cancel]

private lemma dl_isEuclidean {R : Type*} [Field R] [LinearOrder R] [IsOrderedRing R]
    (heuc : IsEuclideanField R) : IsEuclideanField (DyadicLaurent R) := by
  intro x hx
  have hpos : dlPos x := by simpa [LT.lt, sub_zero] using hx
  refine Quotient.inductionOn x (fun a ha => ?_) hpos
  have ha1 : rawPos (rawLift a 1) := (rawPos_lift_iff a 1).mpr ha
  rcases ha with ⟨m0, hm0_lt, hm0_pos⟩
  let a1 := rawLift a 1
  have ha1_lt : ∀ j < 2 * m0, a1.c j = 0 := by
    intro j hj
    simp only [a1, rawLift, pow_one]
    split_ifs with hdvd
    · rcases hdvd with ⟨q, rfl⟩
      rw [Int.mul_ediv_cancel_left q (by decide : (2 : ℤ) ≠ 0)]
      exact hm0_lt q (by omega)
    · rfl
  have ha1_v : a1.v ≤ 2 * m0 := by
    by_contra hlt; push Not at hlt
    have h0 : a1.c (2 * m0) = 0 := a1.zero_lt (2 * m0) hlt
    have hp : a1.c (2 * m0) = a.c m0 := by
      simp [a1, rawLift, pow_one, Int.mul_ediv_cancel_left m0 (by decide : (2 : ℤ) ≠ 0)]
    rw [hp] at h0
    exact ne_of_gt hm0_pos h0
  obtain ⟨r, hr_pos, hr_sq⟩ := pos_sqrt_of_euclidean heuc hm0_pos
  let f : ℕ → R := fun i => a1.c (2 * m0 + i)
  have hf0 : r * r = f 0 := by
    have hp : a1.c (2 * m0) = a.c m0 := by
      simp [a1, rawLift, pow_one, Int.mul_ediv_cancel_left m0 (by decide : (2 : ℤ) ≠ 0)]
    simpa [f, hp] using hr_sq
  let y : RawDyadic R :=
    ⟨a.k + 1, m0, fun m => if m < m0 then 0 else sqrtCoeff r f (m - m0).toNat,
     fun m hm => if_pos hm⟩
  refine ⟨Quotient.mk _ y, Quotient.sound ?_⟩
  refine ⟨a.k + 1, by simp [rawMul, y], Nat.le_succ a.k, fun m => ?_⟩
  rw [rawMul_lift_c y y (le_refl _) (le_refl _) m]
  simp only [Nat.sub_self, show a.k + 1 - a.k = 1 by omega]
  have hyv : (rawLift y 0).v = m0 := by simp [rawLift, y]
  have hyc : (rawLift y 0).c = y.c := funext (rawLift_zero_d y)
  rw [hyv, hyc]
  change cauchyProd m0 m0 y.c y.c m = a1.c m
  unfold cauchyProd
  have h2m : m0 + m0 = 2 * m0 := by omega
  rw [h2m]
  by_cases hm : m < 2 * m0
  · rw [if_pos hm, ha1_lt m hm]
  · rw [if_neg hm]
    have hidx : (m - m0 - m0).toNat = (m - 2 * m0).toNat := by omega
    rw [hidx]
    have hcongr :
        finSum ((m - 2 * m0).toNat + 1) (fun i => y.c (m0 + i) * y.c (m - m0 - i)) =
        finSum ((m - 2 * m0).toNat + 1) (fun i => sqrtCoeff r f i * sqrtCoeff r f ((m - 2 * m0).toNat - i)) := by
      apply finSum_congr
      intro i hi
      have h1 : ¬ m0 + (i : ℤ) < m0 := by omega
      have h2 : ¬ m - m0 - (i : ℤ) < m0 := by omega
      simp only [y, if_neg h1, if_neg h2]
      have hi1 : (m0 + (i : ℤ) - m0).toNat = i := by omega
      have hi2 : (m - m0 - (i : ℤ) - m0).toNat = (m - 2 * m0).toNat - i := by omega
      rw [hi1, hi2]
    rw [hcongr, sqrtCoeff_spec r hr_pos f hf0 (m - 2 * m0).toNat]
    have hm_eq : 2 * m0 + ((m - 2 * m0).toNat : ℤ) = m := by omega
    simp only [f, hm_eq]

/-! ### Embedding `R ↪ DyadicLaurent R`, Infinitesimal `t`, Lifting, and Scaling Automorphism -/

private noncomputable def dlEmb (R : Type*)
    [Field R] [LinearOrder R] [IsOrderedRing R] : OrderFieldEmb R (DyadicLaurent R) where
  toFun := dlOfR
  map_one := rfl
  map_add x y := Quotient.sound ⟨0, le_refl _, le_refl _, fun m => by
    rw [rawAdd_lift_c (rawOfR x) (rawOfR y) (le_refl 0) (le_refl 0) m]
    change (rawLift (rawOfR (x + y)) 0).c m = (rawLift (rawOfR x) 0).c m + (rawLift (rawOfR y) 0).c m
    rw [rawLift_zero_d, rawLift_zero_d, rawLift_zero_d]
    dsimp only [rawOfR]
    split_ifs <;> simp⟩
  map_mul x y := Quotient.sound ⟨0, le_refl _, le_refl _, fun m => by
    rw [rawMul_lift_c (rawOfR x) (rawOfR y) (le_refl 0) (le_refl 0) m]
    change (rawLift (rawOfR (x * y)) 0).c m =
      cauchyProd (rawLift (rawOfR x) 0).v (rawLift (rawOfR y) 0).v
        (rawLift (rawOfR x) 0).c (rawLift (rawOfR y) 0).c m
    rw [rawLift_zero_d]
    have hvx : (rawLift (rawOfR x) 0).v = 0 := by simp [rawLift, rawOfR]
    have hvy : (rawLift (rawOfR y) 0).v = 0 := by simp [rawLift, rawOfR]
    have hcx : (rawLift (rawOfR x) 0).c = (rawOfR x).c := funext (rawLift_zero_d _)
    have hcy : (rawLift (rawOfR y) 0).c = (rawOfR y).c := funext (rawLift_zero_d _)
    rw [hvx, hvy, hcx, hcy]
    dsimp only [rawOfR]
    unfold cauchyProd
    rw [add_zero]
    by_cases hm : m < 0
    · rw [if_pos hm, if_neg (ne_of_lt hm)]
    · rw [if_neg hm]
      by_cases hm0 : m = 0
      · subst hm0; simp [finSum]
      · rw [if_neg hm0]
        symm
        apply finSum_eq_zero
        intro i _
        dsimp only
        by_cases hi0 : i = 0
        · subst hi0
          have hne : m - 0 - (0 : ℕ) ≠ 0 := by omega
          rw [if_neg hne, mul_zero]
        · have hne : (0 : ℤ) + (i : ℤ) ≠ 0 := by omega
          rw [if_neg hne, zero_mul]⟩
  map_lt x y hxy := by
    change dlPos (dlOfR y - dlOfR x)
    have hsub : dlOfR y - dlOfR x = dlOfR (y - x) := by
      apply Quotient.sound
      refine ⟨0, le_refl _, le_refl _, fun m => ?_⟩
      rw [rawAdd_lift_c (rawOfR y) (rawNeg (rawOfR x)) (le_refl 0) (le_refl 0) m]
      change (rawLift (rawOfR y) 0).c m + (rawLift (rawNeg (rawOfR x)) 0).c m = (rawLift (rawOfR (y - x)) 0).c m
      rw [rawNeg_lift_c, rawLift_zero_d, rawLift_zero_d, rawLift_zero_d]
      dsimp only [rawOfR]
      split_ifs <;> simp [sub_eq_add_neg]
    rw [hsub]
    exact ⟨0, fun j hj => if_neg (ne_of_lt hj), by simpa [rawOfR] using sub_pos.mpr hxy⟩

private lemma dl_natCast_eq {R : Type*} [Field R] [LinearOrder R] [IsOrderedRing R] (N : ℕ) :
    (N : DyadicLaurent R) = dlOfR (N : R) := by
  induction N with
  | zero =>
    apply Quotient.sound
    refine ⟨0, le_refl _, le_refl _, fun m => ?_⟩
    simp [rawLift, rawZero, rawOfR]
  | succ k ih =>
    rw [Nat.cast_succ, Nat.cast_succ, ih]
    change (dlEmb R).toFun (k : R) + (dlEmb R).toFun 1 = (dlEmb R).toFun ((k : R) + 1)
    exact ((dlEmb R).map_add (k : R) 1).symm

private lemma dlEps_pos {R : Type*} [Field R] [LinearOrder R] [IsOrderedRing R] :
    (0 : DyadicLaurent R) < dlEps := by
  change dlPos (dlEps - 0)
  rw [sub_zero]
  exact ⟨1, fun j hj => if_neg (ne_of_lt hj), by simp [rawEps, zero_lt_one]⟩

private lemma dl_pos_val_infinitesimal {R : Type*} [Field R] [LinearOrder R] [IsOrderedRing R]
    (a : RawDyadic R) (hpos_val : ∀ j ≤ 0, a.c j = 0) :
    IsInfinitesimal (mkDL a) := by
  intro N
  rw [dl_natCast_eq N]
  have hprod_pos_val : ∀ j ≤ 0, (rawMul (rawOfR (N : R)) a).c j = 0 := by
    intro j hj
    have h1 := rawMul_lift_c (rawOfR (N : R)) a (Nat.zero_le a.k) (le_refl a.k) j
    have hk : (rawMul (rawOfR (N : R)) a).k = a.k := by simp [rawMul, rawOfR]
    rw [hk, Nat.sub_self, rawLift_zero_d] at h1
    rw [h1]
    have hkN : (rawOfR (N : R)).k = 0 := rfl
    rw [hkN]
    have hvN : (rawLift (rawOfR (N : R)) (a.k - 0)).v = 0 := by simp [rawLift, rawOfR]
    have hcN : (rawLift (rawOfR (N : R)) (a.k - 0)).c = fun m => if m = 0 then (N : R) else 0 :=
      funext (rawLift_rawOfR_c (N : R) _)
    rw [hvN, hcN, show (rawLift a 0).v = a.v by simp [rawLift],
        show (rawLift a 0).c = a.c by funext m; rw [rawLift_zero_d]]
    unfold cauchyProd
    split_ifs with hlt
    · rfl
    · apply finSum_eq_zero
      intro i _
      dsimp only
      by_cases hi0 : i = 0
      · subst hi0
        have hja : j - 0 - (0 : ℕ) ≤ 0 := by omega
        rw [hpos_val _ hja, mul_zero]
      · have hne : (0 : ℤ) + (i : ℤ) ≠ 0 := by omega
        rw [if_neg hne, zero_mul]
  let p := rawMul (rawOfR (N : R)) a
  have hp_k : p.k = a.k := by simp [p, rawMul, rawOfR]
  constructor
  · -- -(1) < N * a, i.e., dlPos (N * a + 1)
    change dlPos (mkDL p - -(mkDL rawOne))
    rw [sub_neg_eq_add]
    change rawPos (rawAdd p rawOne)
    refine ⟨0, fun j hj => ?_, ?_⟩
    · show (rawLift p (max p.k 0 - p.k)).c j + (rawLift (rawOfR 1) (max p.k 0 - 0)).c j = 0
      rw [hp_k, Nat.max_zero, Nat.sub_self, Nat.sub_zero, rawLift_zero_d,
          rawLift_rawOfR_c (1 : R) a.k j, hprod_pos_val j (le_of_lt hj),
          if_neg (ne_of_lt hj), add_zero]
    · show 0 < (rawLift p (max p.k 0 - p.k)).c 0 + (rawLift (rawOfR 1) (max p.k 0 - 0)).c 0
      rw [hp_k, Nat.max_zero, Nat.sub_self, Nat.sub_zero, rawLift_zero_d,
          rawLift_rawOfR_c (1 : R) a.k 0, hprod_pos_val 0 (le_refl 0),
          if_pos rfl, zero_add]
      exact zero_lt_one
  · -- N * a < 1, i.e., dlPos (1 - N * a)
    change dlPos (mkDL rawOne - mkDL p)
    change rawPos (rawAdd rawOne (rawNeg p))
    refine ⟨0, fun j hj => ?_, ?_⟩
    · show (rawLift (rawOfR 1) (max 0 p.k - 0)).c j + (rawLift (rawNeg p) (max 0 p.k - p.k)).c j = 0
      rw [hp_k, Nat.zero_max, Nat.sub_self, Nat.sub_zero, rawNeg_lift_c, rawLift_zero_d,
          rawLift_rawOfR_c (1 : R) a.k j, hprod_pos_val j (le_of_lt hj),
          if_neg (ne_of_lt hj), neg_zero, add_zero]
    · show 0 < (rawLift (rawOfR 1) (max 0 p.k - 0)).c 0 + (rawLift (rawNeg p) (max 0 p.k - p.k)).c 0
      rw [hp_k, Nat.zero_max, Nat.sub_self, Nat.sub_zero, rawNeg_lift_c, rawLift_zero_d,
          rawLift_rawOfR_c (1 : R) a.k 0, hprod_pos_val 0 (le_refl 0),
          if_pos rfl, neg_zero, add_zero]
      exact zero_lt_one

private lemma dlEps_infinitesimal {R : Type*} [Field R] [LinearOrder R] [IsOrderedRing R] :
    IsInfinitesimal (dlEps : DyadicLaurent R) :=
  dl_pos_val_infinitesimal rawEps (fun j hj => if_neg (by omega))

private lemma dl_not_archimedean {R : Type*} [Field R] [LinearOrder R] [IsOrderedRing R] :
    ¬ IsArchimedean (DyadicLaurent R) := by
  intro harch
  obtain ⟨N, hN⟩ := harch (dlEps⁻¹)
  have h1 := (dlEps_infinitesimal (R := R) N).2
  have h2 : (dlEps : DyadicLaurent R)⁻¹ * dlEps = 1 := inv_mul_cancel₀ (ne_of_gt dlEps_pos)
  have h3 := mul_lt_mul_of_pos_right hN dlEps_pos
  rw [h2] at h3
  exact not_lt_of_ge (le_of_lt h3) h1

private lemma dl_piGap_iff_base {R : Type*} [Field R] [LinearOrder R] [IsOrderedRing R]
    (heucR : IsEuclideanField R) (r : R) :
    PiGap (dlOfR r) ↔ PiGap r := by
  let ι := dlEmb R
  have heucF : IsEuclideanField (DyadicLaurent R) := dl_isEuclidean heucR
  have hA_iff : ∀ n : ℕ, 1 ≤ n → ∀ c s : R, ArchimedesPair n c s →
      IsInscribedPerimeter n (ι.toFun ((2 : R) ^ (n + 2) * s)) := by
    intro n hn c s hp
    refine ⟨hn, ι.toFun c, ι.toFun s, emb_archimedesPair ι hp, ?_⟩
    rw [ι.map_mul, emb_map_pow_two ι]
  have hB_iff : ∀ n : ℕ, 1 ≤ n → ∀ c s : R, ArchimedesPair n c s →
      IsCircumscribedPerimeter n (ι.toFun ((2 : R) ^ (n + 2) * (s / c))) := by
    intro n hn c s hp
    have hc_ne : c ≠ 0 := ne_of_gt ((archimedesPair_props hp).2.2.2 hn).1
    refine ⟨hn, ι.toFun c, ι.toFun s, emb_archimedesPair ι hp, ?_⟩
    rw [ι.map_mul, emb_map_pow_two ι, emb_map_div ι s c hc_ne]
  constructor
  · intro hF
    apply piGap_of_bounds
    · rintro a ⟨n, hn, c, s, hp, rfl⟩
      have haF : InInscribedSet (ι.toFun ((2 : R) ^ (n + 2) * s)) := ⟨n, hA_iff n hn c s hp⟩
      have hltF : ι.toFun ((2 : R) ^ (n + 2) * s) < ι.toFun r := (piGap_bounds heucF hF).1 _ haF
      by_contra hle; push Not at hle
      exact not_lt_of_ge ((emb_map_le_iff ι _ _).mpr hle) hltF
    · rintro b ⟨n, hn, c, s, hp, rfl⟩
      have hbF : InCircumscribedSet (ι.toFun ((2 : R) ^ (n + 2) * (s / c))) := ⟨n, hB_iff n hn c s hp⟩
      have hltF : ι.toFun r < ι.toFun ((2 : R) ^ (n + 2) * (s / c)) := (piGap_bounds heucF hF).2 _ hbF
      by_contra hle; push Not at hle
      exact not_lt_of_ge ((emb_map_le_iff ι _ _).mpr hle) hltF
  · intro hR
    apply piGap_of_bounds
    · rintro a ⟨n, hn, cF, sF, hpF, rfl⟩
      obtain ⟨cR, sR, hpR⟩ := archimedesPair_exists heucR n
      obtain ⟨rfl, rfl⟩ := archimedesPair_unique (emb_archimedesPair ι hpR) hpF
      have hltR : (2 : R) ^ (n + 2) * sR < r := (piGap_bounds heucR hR).1 _ ⟨n, hn, cR, sR, hpR, rfl⟩
      have := ι.map_lt _ _ hltR
      rwa [ι.map_mul, emb_map_pow_two ι] at this
    · rintro b ⟨n, hn, cF, sF, hpF, rfl⟩
      obtain ⟨cR, sR, hpR⟩ := archimedesPair_exists heucR n
      obtain ⟨rfl, rfl⟩ := archimedesPair_unique (emb_archimedesPair ι hpR) hpF
      have hc_ne : cR ≠ 0 := ne_of_gt ((archimedesPair_props hpR).2.2.2 hn).1
      have hltR : r < (2 : R) ^ (n + 2) * (sR / cR) :=
        (piGap_bounds heucR hR).2 _ ⟨n, hn, cR, sR, hpR, rfl⟩
      have := ι.map_lt _ _ hltR
      rwa [ι.map_mul, emb_map_pow_two ι, emb_map_div ι sR cR hc_ne] at this

private lemma dl_piGap_exists_iff {R : Type*} [Field R] [LinearOrder R] [IsOrderedRing R]
    (heucR : IsEuclideanField R) :
    (∃ x : DyadicLaurent R, PiGap x) ↔ (∃ r : R, PiGap r) := by
  constructor
  · rintro ⟨x, hx⟩
    have heucF : IsEuclideanField (DyadicLaurent R) := dl_isEuclidean heucR
    obtain ⟨c1, s1, hp1⟩ := archimedesPair_exists heucF 1
    have hgt4 : (4 : DyadicLaurent R) < x :=
      lt_trans (inscribed_gt_four heucF (le_refl 1) hp1)
        ((piGap_bounds heucF hx).1 _ ⟨1, le_refl 1, c1, s1, hp1, rfl⟩)
    have hlt8 : x < (8 : DyadicLaurent R) :=
      lt_of_lt_of_le ((piGap_bounds heucF hx).2 _ ⟨1, le_refl 1, c1, s1, hp1, rfl⟩)
        (circumscribed_le_eight heucF (le_refl 1) hp1)
    have hpos : dlPos x := by
      have : (0 : DyadicLaurent R) < x := lt_trans four_pos' hgt4
      simpa [LT.lt, sub_zero] using this
    revert hx hgt4 hlt8 hpos
    refine Quotient.inductionOn x fun a hx hgt4 hlt8 hpos => ?_
    rcases hpos with ⟨m0, hm0_lt, hm0_pos⟩
    have hm0_eq0 : m0 = 0 := by
      rcases lt_trichotomy m0 0 with hneg | hz | hpos0
      · exfalso
        have h8_pos : dlPos (mkDL a - 8) := by
          have h8eq : (8 : DyadicLaurent R) = dlOfR 8 := dl_natCast_eq 8
          rw [h8eq]
          change rawPos (rawAdd a (rawNeg (rawOfR 8)))
          refine ⟨m0, fun j hj => ?_, ?_⟩
          · show (rawLift a (max a.k 0 - a.k)).c j + (rawLift (rawNeg (rawOfR 8)) (max a.k 0 - 0)).c j = 0
            rw [Nat.max_zero, Nat.sub_self, Nat.sub_zero, rawLift_zero_d, rawNeg_lift_c,
                rawLift_rawOfR_c (8 : R) a.k j, if_neg (ne_of_lt (lt_trans hj hneg)),
                hm0_lt j hj, neg_zero, add_zero]
          · show 0 < (rawLift a (max a.k 0 - a.k)).c m0 + (rawLift (rawNeg (rawOfR 8)) (max a.k 0 - 0)).c m0
            rw [Nat.max_zero, Nat.sub_self, Nat.sub_zero, rawLift_zero_d, rawNeg_lift_c,
                rawLift_rawOfR_c (8 : R) a.k m0, if_neg (ne_of_lt hneg), neg_zero, add_zero]
            exact hm0_pos
        exact dlPos_not_both (8 - mkDL a)
          ⟨hlt8, by simpa [neg_sub] using h8_pos⟩
      · exact hz
      · exfalso
        have h4_pos : dlPos (4 - mkDL a) := by
          have h4eq : (4 : DyadicLaurent R) = dlOfR 4 := dl_natCast_eq 4
          rw [h4eq]
          change rawPos (rawAdd (rawOfR 4) (rawNeg a))
          refine ⟨0, fun j hj => ?_, ?_⟩
          · show (rawLift (rawOfR 4) (max 0 a.k - 0)).c j + (rawLift (rawNeg a) (max 0 a.k - a.k)).c j = 0
            rw [Nat.zero_max, Nat.sub_self, Nat.sub_zero, rawNeg_lift_c, rawLift_zero_d,
                rawLift_rawOfR_c (4 : R) a.k j, if_neg (ne_of_lt hj),
                hm0_lt j (lt_trans hj hpos0), neg_zero, add_zero]
          · show 0 < (rawLift (rawOfR 4) (max 0 a.k - 0)).c 0 + (rawLift (rawNeg a) (max 0 a.k - a.k)).c 0
            rw [Nat.zero_max, Nat.sub_self, Nat.sub_zero, rawNeg_lift_c, rawLift_zero_d]
            have h40 : (rawLift (rawOfR (4 : R)) a.k).c 0 = 4 := by simp [rawLift, rawOfR]
            rw [h40, hm0_lt 0 hpos0, neg_zero, add_zero]; exact four_pos'
        exact dlPos_not_both (mkDL a - 4)
          ⟨hgt4, by simpa [neg_sub] using h4_pos⟩
    subst hm0_eq0
    let r0 : R := a.c 0
    have hinf : IsInfinitesimal (dlOfR r0 - mkDL a) := by
      have hdiff : dlOfR r0 - mkDL a =
          mkDL (rawAdd (rawOfR r0) (rawNeg a)) := rfl
      rw [hdiff]
      apply dl_pos_val_infinitesimal
      intro j hj
      show (rawLift (rawOfR r0) (max 0 a.k - 0)).c j + (rawLift (rawNeg a) (max 0 a.k - a.k)).c j = 0
      rw [Nat.zero_max, Nat.sub_self, Nat.sub_zero, rawNeg_lift_c, rawLift_zero_d]
      rcases eq_or_lt_of_le hj with rfl | hlt
      · have h0 : (rawLift (rawOfR r0) a.k).c 0 = r0 := by simp [rawLift, rawOfR]
        rw [h0, add_neg_cancel]
      · rw [rawLift_rawOfR_c r0 a.k j, if_neg (ne_of_lt hlt), hm0_lt j hlt, neg_zero, add_zero]
    have hr0_F : PiGap (dlOfR r0) := (piGap_iff_infinitesimal heucF hx (dlOfR r0)).mpr hinf
    exact ⟨r0, (dl_piGap_iff_base heucR r0).mp hr0_F⟩
  · rintro ⟨r, hr⟩
    exact ⟨dlOfR r, (dl_piGap_iff_base heucR r).mpr hr⟩

/-! ### Explicit Order-Preserving Automorphism `t ↦ 2 * t` Fixing `R` -/

private noncomputable def dyadicRoot2 {R : Type*} [Field R] [LinearOrder R] [IsOrderedRing R]
    (heuc : IsEuclideanField R) : ℕ → { r : R // 0 < r }
  | 0 => ⟨2, two_pos'⟩
  | k + 1 =>
    let prev := dyadicRoot2 heuc k
    let h := pos_sqrt_of_euclidean heuc prev.2
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩

private lemma dyadicRoot2_sq {R : Type*} [Field R] [LinearOrder R] [IsOrderedRing R]
    (heuc : IsEuclideanField R) (k : ℕ) :
    (dyadicRoot2 heuc (k + 1)).1 * (dyadicRoot2 heuc (k + 1)).1 = (dyadicRoot2 heuc k).1 :=
  (Classical.choose_spec (pos_sqrt_of_euclidean heuc (dyadicRoot2 heuc k).2)).2

private lemma dyadicRoot2_pow {R : Type*} [Field R] [LinearOrder R] [IsOrderedRing R]
    (heuc : IsEuclideanField R) (k d : ℕ) :
    (dyadicRoot2 heuc (k + d)).1 ^ (2 ^ d) = (dyadicRoot2 heuc k).1 := by
  induction d with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ, mul_comm (2 ^ m) 2, pow_mul, pow_two, ← Nat.add_assoc, dyadicRoot2_sq heuc (k + m)]
    exact ih

private lemma dyadicRoot2_zpow_mul {R : Type*} [Field R] [LinearOrder R] [IsOrderedRing R]
    (heuc : IsEuclideanField R) (k d : ℕ) (q : ℤ) :
    (dyadicRoot2 heuc (k + d)).1 ^ ((2 : ℤ) ^ d * q) = (dyadicRoot2 heuc k).1 ^ q := by
  rw [zpow_mul]
  have h1 : (dyadicRoot2 heuc (k + d)).1 ^ ((2 : ℤ) ^ d) = (dyadicRoot2 heuc k).1 := by
    have hnat : ((2 : ℤ) ^ d) = ((2 ^ d : ℕ) : ℤ) := by simp
    rw [hnat, zpow_natCast, dyadicRoot2_pow]
  rw [h1]

private noncomputable def rawScale {R : Type*} [Field R] [LinearOrder R] [IsOrderedRing R]
    (heuc : IsEuclideanField R) (sgn : Bool) (x : RawDyadic R) : RawDyadic R where
  k := x.k
  v := x.v
  c := fun m =>
    (if sgn then (dyadicRoot2 heuc x.k).1 else ((dyadicRoot2 heuc x.k).1)⁻¹) ^ m * x.c m
  zero_lt := fun m hm => by rw [x.zero_lt m hm, mul_zero]

private lemma rawScale_lift_c {R : Type*} [Field R] [LinearOrder R] [IsOrderedRing R]
    (heuc : IsEuclideanField R) (sgn : Bool) (x : RawDyadic R) (d : ℕ) (m : ℤ) :
    (rawLift (rawScale heuc sgn x) d).c m = (rawScale heuc sgn (rawLift x d)).c m := by
  dsimp only [rawLift, rawScale]
  by_cases hdvd : (2 : ℤ) ^ d ∣ m
  · rcases hdvd with ⟨q, rfl⟩
    rw [if_pos (dvd_mul_right _ q), if_pos (dvd_mul_right _ q),
        Int.mul_ediv_cancel_left q (two_pow_int_ne_zero d)]
    congr 1
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte, inv_zpow]
      rw [dyadicRoot2_zpow_mul heuc x.k d q]
    · simp only [↓reduceIte]
      rw [dyadicRoot2_zpow_mul heuc x.k d q]
  · rw [if_neg hdvd, if_neg hdvd, mul_zero]

private lemma rawScale_congr {R : Type*} [Field R] [LinearOrder R] [IsOrderedRing R]
    (heuc : IsEuclideanField R) (sgn : Bool) {x y : RawDyadic R} (h : rawEquiv x y) :
    rawEquiv (rawScale heuc sgn x) (rawScale heuc sgn y) := by
  let K := max x.k y.k
  refine ⟨K, le_max_left _ _, le_max_right _ _, fun m => ?_⟩
  change (rawLift (rawScale heuc sgn x) (K - x.k)).c m =
         (rawLift (rawScale heuc sgn y) (K - y.k)).c m
  rw [rawScale_lift_c, rawScale_lift_c]
  simp only [rawScale]
  have hkx : (rawLift x (K - x.k)).k = K := by simp [rawLift]; omega
  have hky : (rawLift y (K - y.k)).k = K := by simp [rawLift]; omega
  rw [hkx, hky, rawEquiv_at_any_K h (le_max_left _ _) (le_max_right _ _) m]

private noncomputable def dlScale {R : Type*} [Field R] [LinearOrder R] [IsOrderedRing R]
    (heuc : IsEuclideanField R) (sgn : Bool) : DyadicLaurent R → DyadicLaurent R :=
  Quotient.lift (fun x => Quotient.mk _ (rawScale heuc sgn x))
    (fun _ _ h => Quotient.sound (rawScale_congr heuc sgn h))

private lemma dlScale_map_add {R : Type*} [Field R] [LinearOrder R] [IsOrderedRing R]
    (heuc : IsEuclideanField R) (x y : DyadicLaurent R) :
    dlScale heuc true (x + y) = dlScale heuc true x + dlScale heuc true y :=
  Quotient.inductionOn₂ x y fun a b => Quotient.sound <| by
    let K := max a.k b.k
    refine ⟨K, by simp [rawScale, rawAdd, K], by simp [rawScale, rawAdd, K], fun m => ?_⟩
    have h1 : (rawLift (rawScale heuc true (rawAdd a b)) (K - (rawScale heuc true (rawAdd a b)).k)).c m =
        (rawScale heuc true (rawLift (rawAdd a b) (K - (rawAdd a b).k))).c m :=
      rawScale_lift_c heuc true (rawAdd a b) _ m
    rw [h1]
    have hka' : (rawScale heuc true a).k ≤ K := le_max_left _ _
    have hkb' : (rawScale heuc true b).k ≤ K := le_max_right _ _
    rw [rawAdd_lift_c (rawScale heuc true a) (rawScale heuc true b) hka' hkb' m,
        rawScale_lift_c, rawScale_lift_c]
    simp only [rawScale, ↓reduceIte]
    have hkab : (rawLift (rawAdd a b) (K - (rawAdd a b).k)).k = K := by simp [rawLift, rawAdd, K]
    have hka : (rawLift a (K - a.k)).k = K := by simp [rawLift]; omega
    have hkb : (rawLift b (K - b.k)).k = K := by simp [rawLift]; omega
    rw [hkab, hka, hkb, rawAdd_lift_c a b (le_max_left _ _) (le_max_right _ _) m, mul_add]

private lemma dlScale_map_mul {R : Type*} [Field R] [LinearOrder R] [IsOrderedRing R]
    (heuc : IsEuclideanField R) (x y : DyadicLaurent R) :
    dlScale heuc true (x * y) = dlScale heuc true x * dlScale heuc true y :=
  Quotient.inductionOn₂ x y fun a b => Quotient.sound <| by
    let K := max a.k b.k
    refine ⟨K, by simp [rawScale, rawMul, K], by simp [rawScale, rawMul, K], fun m => ?_⟩
    have h1 : (rawLift (rawScale heuc true (rawMul a b)) (K - (rawScale heuc true (rawMul a b)).k)).c m =
        (rawScale heuc true (rawLift (rawMul a b) (K - (rawMul a b).k))).c m :=
      rawScale_lift_c heuc true (rawMul a b) _ m
    rw [h1]
    have hka' : (rawScale heuc true a).k ≤ K := le_max_left _ _
    have hkb' : (rawScale heuc true b).k ≤ K := le_max_right _ _
    rw [rawMul_lift_c (rawScale heuc true a) (rawScale heuc true b) hka' hkb' m]
    have hca : (rawLift (rawScale heuc true a) (K - (rawScale heuc true a).k)).c =
        (rawScale heuc true (rawLift a (K - a.k))).c :=
      funext (rawScale_lift_c heuc true a (K - a.k))
    have hcb : (rawLift (rawScale heuc true b) (K - (rawScale heuc true b).k)).c =
        (rawScale heuc true (rawLift b (K - b.k))).c :=
      funext (rawScale_lift_c heuc true b (K - b.k))
    have hva : (rawLift (rawScale heuc true a) (K - (rawScale heuc true a).k)).v =
        (rawLift a (K - a.k)).v := by simp [rawLift, rawScale]
    have hvb : (rawLift (rawScale heuc true b) (K - (rawScale heuc true b).k)).v =
        (rawLift b (K - b.k)).v := by simp [rawLift, rawScale]
    rw [hva, hvb, hca, hcb]
    simp only [rawScale, ↓reduceIte]
    have hkab : (rawLift (rawMul a b) (K - (rawMul a b).k)).k = K := by simp [rawLift, rawMul, K]
    have hka : (rawLift a (K - a.k)).k = K := by simp [rawLift]; omega
    have hkb : (rawLift b (K - b.k)).k = K := by simp [rawLift]; omega
    rw [hkab, hka, hkb, rawMul_lift_c a b (le_max_left _ _) (le_max_right _ _) m]
    unfold cauchyProd
    split_ifs with hm
    · rw [mul_zero]
    · rw [← finSum_mul_left]
      apply finSum_congr
      intro i _
      let rK := (dyadicRoot2 heuc K).1
      have hne : rK ≠ 0 := ne_of_gt (dyadicRoot2 heuc K).2
      have hzp : rK ^ m =
          rK ^ ((rawLift a (K - a.k)).v + (i : ℤ)) *
          rK ^ (m - (rawLift a (K - a.k)).v - (i : ℤ)) := by
        rw [← zpow_add₀ hne]
        congr 1; omega
      change rK ^ m * ((rawLift a (K - a.k)).c ((rawLift a (K - a.k)).v + ↑i) *
          (rawLift b (K - b.k)).c (m - (rawLift a (K - a.k)).v - ↑i)) =
        (rK ^ ((rawLift a (K - a.k)).v + ↑i) * (rawLift a (K - a.k)).c ((rawLift a (K - a.k)).v + ↑i)) *
        (rK ^ (m - (rawLift a (K - a.k)).v - ↑i) * (rawLift b (K - b.k)).c (m - (rawLift a (K - a.k)).v - ↑i))
      rw [hzp, mul_assoc, mul_assoc]
      congr 1
      rw [← mul_assoc, mul_comm (rK ^ (m - (rawLift a (K - a.k)).v - ↑i)), mul_assoc]

private lemma dlScale_map_lt {R : Type*} [Field R] [LinearOrder R] [IsOrderedRing R]
    (heuc : IsEuclideanField R) (x y : DyadicLaurent R) (hxy : x < y) :
    dlScale heuc true x < dlScale heuc true y := by
  have hpos : dlPos (y - x) := hxy
  have hsub : dlScale heuc true y - dlScale heuc true x = dlScale heuc true (y - x) := by
    refine Quotient.inductionOn₂ x y fun a b => Quotient.sound ?_
    let K := max b.k a.k
    refine ⟨K, by simp [rawAdd, rawNeg, rawScale, K], by simp [rawAdd, rawNeg, rawScale, K], fun m => ?_⟩
    have hkb' : (rawScale heuc true b).k ≤ K := le_max_left _ _
    have hka' : (rawNeg (rawScale heuc true a)).k ≤ K := le_max_right _ _
    have hks : (rawScale heuc true (rawAdd b (rawNeg a))).k = (rawAdd b (rawNeg a)).k := rfl
    have hkna : (rawNeg (rawScale heuc true a)).k = a.k := rfl
    rw [hks, rawAdd_lift_c (rawScale heuc true b) (rawNeg (rawScale heuc true a)) hkb' hka' m,
        hkna, rawNeg_lift_c, rawScale_lift_c, rawScale_lift_c,
        rawScale_lift_c heuc true (rawAdd b (rawNeg a)) (K - (rawAdd b (rawNeg a)).k) m]
    simp only [rawScale, ↓reduceIte]
    have hkb : (rawLift b (K - b.k)).k = K := by simp [rawLift]; omega
    have hka : (rawLift a (K - a.k)).k = K := by simp [rawLift]; omega
    have hkba : (rawLift (rawAdd b (rawNeg a)) (K - (rawAdd b (rawNeg a)).k)).k = K := by
      simp [rawLift, rawAdd, rawNeg, K]
    have hkb0 : b.k ≤ K := le_max_left _ _
    have hka0 : (rawNeg a).k ≤ K := le_max_right _ _
    have hka1 : (rawNeg a).k = a.k := rfl
    rw [hkb, hka, hkba, rawAdd_lift_c b (rawNeg a) hkb0 hka0 m,
        hka1, rawNeg_lift_c, mul_add, mul_neg]
  change dlPos (dlScale heuc true y - dlScale heuc true x)
  rw [hsub]
  revert hpos
  refine Quotient.inductionOn (y - x) fun a ⟨m, hm_lt, hm_pos⟩ => ?_
  refine ⟨m, fun j hj => ?_, ?_⟩
  · show (dyadicRoot2 heuc a.k).1 ^ j * a.c j = 0
    rw [hm_lt j hj, mul_zero]
  · show 0 < (dyadicRoot2 heuc a.k).1 ^ m * a.c m
    exact mul_pos (zpow_pos (dyadicRoot2 heuc a.k).2 m) hm_pos

private noncomputable def dlScaleAut {R : Type*} [Field R] [LinearOrder R] [IsOrderedRing R]
    (heuc : IsEuclideanField R) : OrderFieldAut (DyadicLaurent R) where
  toFun := dlScale heuc true
  invFun := dlScale heuc false
  left_inv x := Quotient.inductionOn x fun a => Quotient.sound <| by
    refine ⟨a.k, le_refl _, le_refl _, fun m => ?_⟩
    simp only [Nat.sub_self, rawLift_zero_d, rawScale, Bool.false_eq_true, ↓reduceIte,
      inv_zpow, ← mul_assoc]
    have hne : (dyadicRoot2 heuc a.k).1 ^ m ≠ 0 :=
      zpow_ne_zero m (ne_of_gt (dyadicRoot2 heuc a.k).2)
    rw [inv_mul_cancel₀ hne, one_mul]
  right_inv x := Quotient.inductionOn x fun a => Quotient.sound <| by
    refine ⟨a.k, le_refl _, le_refl _, fun m => ?_⟩
    simp only [Nat.sub_self, rawLift_zero_d, rawScale, Bool.false_eq_true, ↓reduceIte,
      inv_zpow, ← mul_assoc]
    have hne : (dyadicRoot2 heuc a.k).1 ^ m ≠ 0 :=
      zpow_ne_zero m (ne_of_gt (dyadicRoot2 heuc a.k).2)
    rw [mul_inv_cancel₀ hne, one_mul]
  map_one := Quotient.sound ⟨0, le_refl _, le_refl _, fun m => by
    simp only [Nat.sub_self, rawLift_zero_d, rawScale, rawOne, rawOfR, ↓reduceIte]
    split_ifs with hm
    · subst hm; simp
    · rw [mul_zero]⟩
  map_add := dlScale_map_add heuc
  map_mul := dlScale_map_mul heuc
  map_lt := dlScale_map_lt heuc

private lemma dlScaleAut_fixes_R {R : Type*} [Field R] [LinearOrder R] [IsOrderedRing R]
    (heuc : IsEuclideanField R) (r : R) :
    (dlScaleAut heuc).toFun (dlOfR r) = dlOfR r := by
  apply Quotient.sound
  refine ⟨0, le_refl _, le_refl _, fun m => ?_⟩
  simp only [Nat.sub_self, rawLift_zero_d, rawScale, rawOfR, ↓reduceIte]
  split_ifs with hm
  · subst hm; simp
  · rw [mul_zero]

private lemma dlScaleAut_eps {R : Type*} [Field R] [LinearOrder R] [IsOrderedRing R]
    (heuc : IsEuclideanField R) :
    (dlScaleAut heuc).toFun dlEps = (2 : DyadicLaurent R) * dlEps := by
  have h2 : (2 : DyadicLaurent R) = dlOfR 2 := by simpa using dl_natCast_eq (R := R) 2
  rw [h2]
  apply Quotient.sound
  refine ⟨0, le_refl _, by simp [rawMul, rawOfR, rawEps], fun m => ?_⟩
  rw [rawMul_lift_c (rawOfR 2) rawEps (le_refl 0) (le_refl 0) m]
  change (rawLift (rawScale heuc true rawEps) 0).c m =
    cauchyProd (rawLift (rawOfR (2 : R)) 0).v (rawLift (rawEps : RawDyadic R) 0).v
      (rawLift (rawOfR (2 : R)) 0).c (rawLift (rawEps : RawDyadic R) 0).c m
  have hv2 : (rawLift (rawOfR (2 : R)) 0).v = 0 := by simp [rawLift, rawOfR]
  have hve : (rawLift (rawEps : RawDyadic R) 0).v = 1 := by simp [rawLift, rawEps]
  have hc2 : (rawLift (rawOfR (2 : R)) 0).c = (rawOfR 2).c := funext (rawLift_zero_d _)
  have hce : (rawLift (rawEps : RawDyadic R) 0).c = (rawEps : RawDyadic R).c := funext (rawLift_zero_d _)
  rw [rawLift_zero_d, hv2, hve, hc2, hce]
  simp only [rawScale, rawEps, ↓reduceIte]
  unfold cauchyProd
  rw [zero_add]
  by_cases hm1 : m = 1
  · subst hm1
    simp [finSum, rawOfR, dyadicRoot2]
  · rw [if_neg hm1, mul_zero]
    split_ifs with hlt
    · rfl
    · symm
      apply finSum_eq_zero
      intro i _
      by_cases hi0 : i = 0
      · subst hi0
        simp [hm1]
      · simp [rawOfR, hi0]

private lemma part6_proved (R : Type u) [Field R] [LinearOrder R] [IsOrderedRing R]
    (heucR : IsEuclideanField R) :
    ∃ (F : Type u) (_ : Field F) (_ : LinearOrder F) (_ : IsOrderedRing F)
      (ι : OrderFieldEmb R F) (t : F) (σ : OrderFieldAut F),
      IsEuclideanField F ∧
      ¬ IsArchimedean F ∧
      0 < t ∧ IsInfinitesimal t ∧
      ((∃ x : F, PiGap x) ↔ (∃ r : R, PiGap r)) ∧
      (∀ r0 : R, PiGap r0 →
        ∀ c : R, PiGap (ι.toFun r0 + ι.toFun c * t)) ∧
      (∀ r : R, σ.toFun (ι.toFun r) = ι.toFun r) ∧
      σ.toFun t = (2 : F) * t := by
  refine ⟨DyadicLaurent R, dlField R, dlLinearOrder R, dlIsOrderedRing R,
    dlEmb R, dlEps, dlScaleAut heucR,
    dl_isEuclidean heucR, dl_not_archimedean, dlEps_pos, dlEps_infinitesimal,
    dl_piGap_exists_iff heucR, ?_, dlScaleAut_fixes_R heucR, dlScaleAut_eps heucR⟩
  intro r0 hr0 c
  have heucF : IsEuclideanField (DyadicLaurent R) := dl_isEuclidean heucR
  have hr0F : PiGap (dlOfR r0) := (dl_piGap_iff_base heucR r0).mpr hr0
  refine (piGap_iff_infinitesimal heucF hr0F _).mpr ?_
  change IsInfinitesimal ((dlOfR r0 + dlOfR c * dlEps) - dlOfR r0)
  rw [add_sub_cancel_left]
  change IsInfinitesimal (mkDL (rawMul (rawOfR c) rawEps))
  apply dl_pos_val_infinitesimal
  intro j hj
  have h1 := rawMul_lift_c (rawOfR c) rawEps (le_refl 0) (le_refl 0) j
  have hk : (rawMul (rawOfR c) rawEps).k = 0 := by simp [rawMul, rawOfR, rawEps]
  rw [hk, Nat.sub_self, rawLift_zero_d] at h1
  rw [h1]
  have hkc : (rawOfR c).k = 0 := rfl
  have hke : (rawEps : RawDyadic R).k = 0 := rfl
  have hv : (rawLift (rawOfR c) 0).v = 0 := by simp [rawLift, rawOfR]
  have hve : (rawLift (rawEps : RawDyadic R) 0).v = 1 := by simp [rawLift, rawEps]
  rw [hkc, hke, Nat.sub_self, hv, hve]
  unfold cauchyProd
  rw [if_pos (by omega)]

end DyadicField

/-!
## Section 5: Assembly of `OMA.S_mo_433548.main`
-/

private theorem main_proved : type_of% @OMA.S_mo_433548.main :=
  ⟨fun _ _ _ _ heuc => part1_proved heuc,
   fun _ _ _ _ => part2_proved,
   fun _ _ _ _ heuc => part3_proved heuc,
   fun _ _ _ _ heuc hna => part4_proved heuc hna,
   fun _ _ _ _ _ σ => part5_proved σ,
   fun R _ _ _ heucR => part6_proved R heucR⟩

end OMA.S_mo_433548.Proof

open OMA.S_mo_433548 in
theorem OMA.solution : type_of% @OMA.S_mo_433548.main :=
  OMA.S_mo_433548.Proof.main_proved
