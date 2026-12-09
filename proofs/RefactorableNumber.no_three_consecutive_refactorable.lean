import FormalConjectures.Wikipedia.RefactorableNumber

/-! Zelinsky's theorem on three consecutive refactorable numbers via Luo-Lin's proof of Ljunggren's equation. -/

namespace Zel

open Zsqrtd

def u : (ℤ√2)ˣ := ⟨⟨1, 1⟩, ⟨-1, 1⟩, by ext <;> simp, by ext <;> simp⟩
def Q (n : ℤ) : ℤ := ((u ^ n : (ℤ√2)ˣ) : ℤ√2).re
def P (n : ℤ) : ℤ := ((u ^ n : (ℤ√2)ˣ) : ℤ√2).im
def sgn (n : ℤ) : ℤ := (((-1 : ℤˣ) ^ n : ℤˣ) : ℤ)

lemma coe_u_zpow (n : ℤ) : ((u ^ n : (ℤ√2)ˣ) : ℤ√2) = ⟨Q n, P n⟩ := by ext <;> rfl
lemma Q_zero : Q 0 = 1 := by simp [Q]
lemma P_zero : P 0 = 0 := by simp [P]

lemma Q_add_one (n : ℤ) : Q (n + 1) = Q n + 2 * P n := by
  have h : ((u ^ (n + 1) : (ℤ√2)ˣ) : ℤ√2) = ((u ^ n : (ℤ√2)ˣ) : ℤ√2) * ⟨1, 1⟩ := by rw [zpow_add_one]; rfl
  have := congrArg Zsqrtd.re h
  rw [coe_u_zpow, coe_u_zpow] at this
  simpa [Q, mul_comm] using this

lemma P_add_one (n : ℤ) : P (n + 1) = Q n + P n := by
  have h : ((u ^ (n + 1) : (ℤ√2)ˣ) : ℤ√2) = ((u ^ n : (ℤ√2)ˣ) : ℤ√2) * ⟨1, 1⟩ := by rw [zpow_add_one]; rfl
  have := congrArg Zsqrtd.im h
  rw [coe_u_zpow, coe_u_zpow] at this
  simpa using this

lemma Q_one : Q 1 = 1 := by simpa [Q_zero, P_zero] using Q_add_one 0
lemma P_one : P 1 = 1 := by simpa [Q_zero, P_zero] using P_add_one 0

lemma sgn_sq (n : ℤ) : sgn n * sgn n = 1 := by
  rw [show sgn n * sgn n = sgn (n + n) by simp [sgn, zpow_add]]
  rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ n) with h | h <;>
    rw [sgn, ← two_mul, mul_comm, zpow_mul, h] <;> simp

lemma sgn_odd {n : ℤ} (h : Odd n) : sgn n = -1 := by simp [sgn, h.neg_one_zpow]
lemma sgn_even {n : ℤ} (h : Even n) : sgn n = 1 := by simp [sgn, h.neg_one_zpow]

lemma Q_sq_sub (n : ℤ) : Q n ^ 2 - 2 * P n ^ 2 = sgn n := by
  have hu : Units.map (Zsqrtd.normMonoidHom (d := 2)) u = -1 := by
    ext; show Zsqrtd.norm (⟨1, 1⟩ : ℤ√2) = -1; simp [Zsqrtd.norm_def]
  have h := congrArg Units.val (map_zpow (Units.map (Zsqrtd.normMonoidHom (d := 2))) u n)
  rw [hu] at h; unfold sgn; rw [← h]
  show _ = Zsqrtd.norm ((u ^ n : (ℤ√2)ˣ) : ℤ√2)
  rw [coe_u_zpow, Zsqrtd.norm_def]; ring

lemma Q_add (m n : ℤ) : Q (m + n) = Q m * Q n + 2 * (P m * P n) := by
  have h := congrArg Zsqrtd.re (congrArg Units.val (zpow_add u m n))
  rw [Units.val_mul, coe_u_zpow, coe_u_zpow, coe_u_zpow] at h
  simp at h; rw [h]; ring

lemma P_add (m n : ℤ) : P (m + n) = Q m * P n + P m * Q n := by
  have h := congrArg Zsqrtd.im (congrArg Units.val (zpow_add u m n))
  rw [Units.val_mul, coe_u_zpow, coe_u_zpow, coe_u_zpow] at h
  simpa using h

lemma Q_two_mul (n : ℤ) : Q (2 * n) = Q n ^ 2 + 2 * P n ^ 2 := by rw [two_mul, Q_add]; ring
lemma P_two_mul (n : ℤ) : P (2 * n) = 2 * P n * Q n := by rw [two_mul, P_add]; ring

lemma Q_neg_P_neg (n : ℤ) : Q (-n) = sgn n * Q n ∧ P (-n) = -(sgn n * P n) := by
  have e1 := Q_add n (-n); rw [add_neg_cancel, Q_zero] at e1
  have e2 := P_add n (-n); rw [add_neg_cancel, P_zero] at e2
  constructor
  · linear_combination (-(Q (-n))) * sgn_sq n + sgn n * (-(Q n) * e1 + 2 * P n * e2 - Q (-n) * Q_sq_sub n)
  · linear_combination (-(P (-n))) * sgn_sq n + sgn n * (P n * e1 - Q n * e2 - P (-n) * Q_sq_sub n)

lemma P_neg (n : ℤ) : P (-n) = -(sgn n * P n) := (Q_neg_P_neg n).2
lemma Q_neg (n : ℤ) : Q (-n) = sgn n * Q n := (Q_neg_P_neg n).1

lemma Q_dvd_P_add (n k : ℤ) : Q k ∣ P (n + 2 * k) + sgn k * P n :=
  ⟨2 * Q n * P k + 2 * P n * Q k, by rw [P_add, Q_two_mul, P_two_mul]; linear_combination (-P n) * Q_sq_sub k⟩

lemma pos_nat (n : ℕ) : 1 ≤ Q n ∧ 0 ≤ P n ∧ (1 ≤ n → 1 ≤ P n) := by
  induction n with
  | zero => simp [Q_zero, P_zero]
  | succ n ih => push_cast; rw [Q_add_one, P_add_one]; omega

lemma P_pos_of_odd {n : ℤ} (h : Odd n) : 1 ≤ P n := by
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn; exact (pos_nat n).2.2 (by rcases h with ⟨k, hk⟩; omega)
  · have := (pos_nat (-n).toNat).2.2 (by omega)
    rw [Int.toNat_of_nonneg (by omega), P_neg, sgn_odd h] at this; linarith

def f : Pell.Solution₁ 2 := Pell.Solution₁.mk 3 2 (by norm_num)

lemma f_isFundamental : Pell.IsFundamental f := by
  refine ⟨by simp [f], by simp [f], fun {b} hb => ?_⟩
  have hp := b.prop; simp only [f, Pell.Solution₁.x_mk]; by_contra hlt
  have hx : b.x = 2 := by omega
  rw [hx] at hp; omega

theorem neg_pell_classify {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 - 2 * b ^ 2 = -1) :
    ∃ n : ℤ, Odd n ∧ a = Q n ∧ b = P n := by
  set s : Pell.Solution₁ 2 := Pell.Solution₁.mk (a + 2 * b) (a + b) (by linear_combination -h)
  obtain ⟨m, hm⟩ := f_isFundamental.eq_pow_of_nonneg (a := s) (by simp [s]; nlinarith) (by simp [s]; omega)
  have hsq : ((u : ℤ√2)) ^ 2 = ⟨3, 2⟩ := by ext <;> simp [u, sq]
  have hc : ((u ^ (2 * (m : ℤ)) : (ℤ√2)ˣ) : ℤ√2) = ⟨a + 2 * b, a + b⟩ := by
    have h1 := congrArg (fun t : Pell.Solution₁ 2 => (t : ℤ√2)) hm
    simp only [s, Pell.Solution₁.coe_mk] at h1
    rw [h1, zpow_mul, zpow_natCast, zpow_two]; push_cast; rw [← sq, hsq]; rfl
  rw [coe_u_zpow] at hc
  have hQ := congrArg Zsqrtd.re hc; have hP := congrArg Zsqrtd.im hc; simp only at hQ hP
  have h2 : 2 * (m : ℤ) = (2 * m - 1) + 1 := by ring
  rw [h2, Q_add_one] at hQ; rw [h2, P_add_one] at hP
  exact ⟨2 * m - 1, ⟨m - 1, by ring⟩, by omega, by omega⟩

def stp (a : ℕ) (s : ℕ × ℕ) : ℕ × ℕ := ((s.1 + 2 * s.2) % a, (s.1 + s.2) % a)

def qp (a : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1 % a, 0)
  | n + 1 => stp a (qp a n)

def isSqMod (a v : ℕ) : Bool := (List.range a).any fun t => t * t % a == v

def mods : List (ℕ × ℕ) :=
  [(13, 28), (113, 56), (3, 8), (7, 6), (83, 168), (41, 10), (19, 40), (31, 30), (281, 280), (71, 70), (241, 80)]

def bad (a T r : ℕ) : Bool := !isSqMod a (qp a (r % T)).2

def sieveOK : Bool := (List.range 1680).all fun r =>
  r % 2 == 0 || [1, 7, 833, 839].contains (r % 840) || mods.any fun m => bad m.1 m.2 r

def periodOK : Bool :=
  mods.all fun m => qp m.1 m.2 == (1 % m.1, 0) && 1680 % m.2 == 0 && m.2 % 2 == 0 && 0 < m.1

set_option maxRecDepth 100000 in
theorem sieveOK_eq : sieveOK = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem periodOK_eq : periodOK = true := by decide +kernel

lemma qp_spec (a n : ℕ) : (Q n : ZMod a) = (qp a n).1 ∧ (P n : ZMod a) = (qp a n).2 := by
  induction n with
  | zero => simp [qp, Q_zero, P_zero]
  | succ n ih =>
    have h1 := Q_add_one (n : ℤ); have h2 := P_add_one (n : ℤ)
    push_cast at h1 h2 ⊢; simp only [qp, stp, ZMod.natCast_mod]
    rw [h1, h2]; push_cast; rw [ih.1, ih.2]; exact ⟨rfl, rfl⟩

lemma period_mul {a T : ℕ} (hT : qp a T = (1 % a, 0)) (hev : Even T) (j : ℤ) :
    (Q (T * j) : ZMod a) = 1 ∧ (P (T * j) : ZMod a) = 0 := by
  have hQ : (Q T : ZMod a) = 1 := by rw [(qp_spec a T).1, hT]; simp
  have hP : (P T : ZMod a) = 0 := by rw [(qp_spec a T).2, hT]; simp
  have hs : sgn (T : ℤ) = 1 := sgn_even (by exact_mod_cast hev)
  induction j using Int.induction_on with
  | zero => simp [Q_zero, P_zero]
  | succ j ih => rw [mul_add, mul_one, Q_add, P_add]; push_cast; rw [ih.1, ih.2, hQ, hP]; simp
  | pred j ih =>
    rw [show (T : ℤ) * (-(j : ℤ) - 1) = T * -j + -T by ring, Q_add, P_add, Q_neg, P_neg, hs]
    push_cast; rw [ih.1, ih.2, hQ, hP]; simp

lemma QP_mod {a T : ℕ} (hT : qp a T = (1 % a, 0)) (hev : Even T) (hTpos : 0 < T) (n : ℤ) :
    (Q n : ZMod a) = (qp a (n % T).toNat).1 ∧ (P n : ZMod a) = (qp a (n % T).toNat).2 := by
  set r := (n % T).toNat with hr
  have hrz : (r : ℤ) = n % T := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hTpos.ne'))
  have hn : n = (r : ℤ) + T * (n / T) := by rw [hrz]; exact (Int.emod_add_mul_ediv n T).symm
  constructor
  · rw [hn, Q_add]; push_cast; rw [(period_mul hT hev _).1, (period_mul hT hev _).2, (qp_spec a r).1]; ring
  · rw [hn, P_add]; push_cast; rw [(period_mul hT hev _).1, (period_mul hT hev _).2, (qp_spec a r).2]; ring

lemma cast_mod {x : ℤ} {a c : ℕ} (h : (x : ZMod a) = (c : ZMod a)) : x % a = (c : ℤ) % a := by
  rwa [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff'] at h

lemma isSqMod_of {a T : ℕ} (ha : 0 < a) (hT : qp a T = (1 % a, 0)) (hev : Even T)
    (hdvd : T ∣ 1680) {n : ℤ} (hsq : IsSquare (P n)) :
    isSqMod a (qp a ((n % 1680).toNat % T)).2 = true := by
  have : NeZero a := ⟨ha.ne'⟩
  have hTpos : 0 < T := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
  set r := (n % 1680).toNat % T with hr
  have hrz : ((r : ℕ) : ℤ) = n % T := by
    rw [hr]; push_cast; rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
    exact Int.emod_emod_of_dvd n (by exact_mod_cast hdvd)
  have hreq : r = (n % T).toNat := by omega
  have hPn := (QP_mod hT hev hTpos n).2; rw [← hreq] at hPn
  obtain ⟨y, hy⟩ := hsq
  have hv : (qp a r).2 < a := by cases r with | zero => simpa [qp] using ha | succ => exact Nat.mod_lt _ ha
  unfold isSqMod; rw [List.any_eq_true]
  refine ⟨(y : ZMod a).val, List.mem_range.2 (ZMod.val_lt _), ?_⟩
  rw [beq_iff_eq]
  have h1 : (((y : ZMod a).val * (y : ZMod a).val : ℕ) : ZMod a) = ((qp a r).2 : ZMod a) := by
    push_cast; rw [ZMod.natCast_zmod_val, ← hPn, hy]; push_cast; ring
  rw [ZMod.natCast_eq_natCast_iff'] at h1; rw [h1, Nat.mod_eq_of_lt hv]

theorem sieve {n : ℤ} (hodd : Odd n) (hsq : IsSquare (P n)) :
    n % 840 = 1 ∨ n % 840 = 7 ∨ n % 840 = 833 ∨ n % 840 = 839 := by
  set r := (n % 1680).toNat with hr
  have hr0 : (r : ℤ) = n % 1680 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  have h840 : n % 840 = ((r % 840 : ℕ) : ℤ) := by
    push_cast; rw [hr0]; exact (Int.emod_emod_of_dvd n (by norm_num)).symm
  have hodd' : r % 2 = 1 := by rcases hodd with ⟨k, hk⟩; omega
  have hs := sieveOK_eq; unfold sieveOK at hs; rw [List.all_eq_true] at hs
  have := hs r (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, beq_iff_eq, hodd', List.any_eq_true] at this
  rcases this with (h | h) | ⟨m, hm, hb⟩
  · omega
  · simp only [List.contains_iff_mem, List.mem_cons, List.mem_nil_iff, or_false] at h; rw [h840]; omega
  · exfalso; have hp := periodOK_eq; unfold periodOK at hp; rw [List.all_eq_true] at hp
    have := hp m hm; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    obtain ⟨⟨⟨hT, hd⟩, he⟩, ha⟩ := this
    have := isSqMod_of ha hT (Nat.even_iff.2 he) (Nat.dvd_of_mod_eq_zero hd) hsq
    rw [← hr] at this; simp [bad, this] at hb

lemma res40 {k : ℤ} (hk : k % 12 = 9) :
    Q k % 8 = 1 ∧ P k % 2 = 1 ∧ P (k + 1) % 4 = 2 ∧ P (k + 1) % 5 = 3 := by
  have hT : qp 40 24 = (1 % 40, 0) := by decide +kernel
  have hchk : ∀ r ∈ ([9, 21] : List ℕ), (qp 40 r).1 % 8 = 1 ∧ (qp 40 r).2 % 2 = 1 ∧
      (qp 40 (r + 1)).2 % 4 = 2 ∧ (qp 40 (r + 1)).2 % 5 = 3 := by decide +kernel
  have h1 := QP_mod hT (by decide) (by norm_num) k
  have h2 := QP_mod hT (by decide) (by norm_num) (k + 1)
  simp only [Nat.cast_ofNat] at h1 h2
  rcases (by omega : k % 24 = 9 ∨ k % 24 = 21) with h | h
  · have h' : (k + 1) % 24 = 10 := by omega
    rw [h] at h1; rw [h'] at h2
    have a1 := cast_mod h1.1; have a2 := cast_mod h1.2; have a3 := cast_mod h2.2
    obtain ⟨c1, c2, c3, c4⟩ := hchk 9 (by simp); dsimp at c1 c2 c3 c4
    simp only [show ((9 : ℤ)).toNat = 9 from rfl, show ((10 : ℤ)).toNat = 10 from rfl] at a1 a2 a3; omega
  · have h' : (k + 1) % 24 = 22 := by omega
    rw [h] at h1; rw [h'] at h2
    have a1 := cast_mod h1.1; have a2 := cast_mod h1.2; have a3 := cast_mod h2.2
    obtain ⟨c1, c2, c3, c4⟩ := hchk 21 (by simp); dsimp at c1 c2 c3 c4
    simp only [show ((21 : ℤ)).toNat = 21 from rfl, show ((22 : ℤ)).toNat = 22 from rfl] at a1 a2 a3; omega

lemma J_congr {a b R : ℤ} {Rn : ℕ} (hR : (Rn : ℤ) = R) (h : R ∣ a - b) :
    jacobiSym a Rn = jacobiSym b Rn :=
  jacobiSym.mod_left' (Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd (hR ▸ h)))

lemma J_sq_one {a x : ℤ} {Rn : ℕ} (h : (Rn : ℤ) ∣ a - x ^ 2) (hc : IsCoprime x Rn) :
    jacobiSym a Rn = 1 := by
  rw [J_congr rfl h]; exact jacobiSym.sq_one' (Int.isCoprime_iff_gcd_eq_one.1 hc)

lemma R_dvd {k m : ℤ} (hk : Odd k) :
    (8 * P k ^ 2 - 4 * P k - 1) ∣ P (1 + (24 * m - 8) * k) + P (1 + 4 * k) := by
  set R := 8 * P k ^ 2 - 4 * P k - 1 with hR
  have e := Q_sq_sub k; rw [sgn_odd hk] at e
  have h6 : R ∣ Q (6 * k) := by
    have h1 : Q (6 * k) = Q (2 * k) * (Q (2 * k) ^ 2 + 6 * P (2 * k) ^ 2) := by
      rw [show 6 * k = 2 * k + 2 * (2 * k) by ring, Q_add, Q_two_mul (2 * k), P_two_mul (2 * k)]; ring
    have hfac : Q (2 * k) ^ 2 + 6 * P (2 * k) ^ 2 = (8 * P k ^ 2 + 4 * P k - 1) * R := by
      rw [Q_two_mul, P_two_mul, hR]; linear_combination (30 * P k ^ 2 + Q k ^ 2 - 1) * e
    rw [h1, hfac]; exact ⟨Q (2 * k) * (8 * P k ^ 2 + 4 * P k - 1), by ring⟩
  have hstep (x : ℤ) : R ∣ P (x + 12 * k) + P x := by
    have := Q_dvd_P_add x (6 * k)
    rw [sgn_even ⟨3 * k, by ring⟩, one_mul, show x + 2 * (6 * k) = x + 12 * k by ring] at this
    exact h6.trans this
  have h24 (y : ℤ) : R ∣ P (y + 24 * k) - P y := by
    have a := hstep (y + 12 * k); rw [show y + 12 * k + 12 * k = y + 24 * k by ring] at a
    have := dvd_sub a (hstep y)
    rwa [show P (y + 24 * k) + P (y + 12 * k) - (P (y + 12 * k) + P y) = P (y + 24 * k) - P y by ring] at this
  have hj (j x : ℤ) : R ∣ P (x + 24 * k * j) - P x := by
    induction j using Int.induction_on with
    | zero => simp
    | succ j ih =>
      have := dvd_add (h24 (x + 24 * k * j)) ih
      rwa [show x + 24 * k * j + 24 * k = x + 24 * k * (j + 1) by ring, sub_add_sub_cancel] at this
    | pred j ih =>
      have h := h24 (x + 24 * k * (-j - 1))
      rw [show x + 24 * k * (-j - 1) + 24 * k = x + 24 * k * -j by ring] at h
      have hd := dvd_sub ih h
      rwa [show P (x + 24 * k * -(j : ℤ)) - P x -
          (P (x + 24 * k * -(j : ℤ)) - P (x + 24 * k * (-(j : ℤ) - 1))) =
          P (x + 24 * k * (-(j : ℤ) - 1)) - P x by abel] at hd
  have a := hj (m - 1) (1 + 4 * k + 12 * k)
  rw [show 1 + 4 * k + 12 * k + 24 * k * (m - 1) = 1 + (24 * m - 8) * k by ring] at a
  have hd := dvd_add a (hstep (1 + 4 * k))
  rwa [show P (1 + (24 * m - 8) * k) - P (1 + 4 * k + 12 * k) + (P (1 + 4 * k + 12 * k) + P (1 + 4 * k)) =
      P (1 + (24 * m - 8) * k) + P (1 + 4 * k) by abel] at hd

theorem theorem_1_1 {k m : ℤ} (hk0 : 0 < k) (hk : k % 12 = 9) :
    jacobiSym (P (1 + (24 * m - 8) * k)) (8 * P k ^ 2 - 4 * P k - 1).toNat = -1 := by
  have hko : Odd k := Int.odd_iff.2 (by omega)
  obtain ⟨hq8, hp2, hp4, hp5⟩ := res40 hk
  have hpos := pos_nat k.toNat
  rw [Int.toNat_of_nonneg hk0.le] at hpos
  set p := P k; set q := Q k; set p' := P (k + 1); set q' := Q (k + 1)
  have hp1 : 1 ≤ p := hpos.2.2 (by omega)
  have hq1 : 1 ≤ q := hpos.1
  have e := Q_sq_sub k; rw [sgn_odd hko] at e
  have e' := Q_sq_sub (k + 1); rw [sgn_even (Int.even_iff.2 (by omega))] at e'
  have hp' : p' = q + p := P_add_one k
  have hq' : q' = q + 2 * p := Q_add_one k
  have hP14 : P (1 + 4 * k) = (q ^ 2 + 2 * p ^ 2) ^ 2 + 2 * (2 * p * q) ^ 2 +
      2 * (2 * p * q) * (q ^ 2 + 2 * p ^ 2) := by
    rw [show 1 + 4 * k = 2 * (2 * k) + 1 by ring, P_add_one]; simp only [Q_two_mul, P_two_mul, q, p]
  have hdvd := R_dvd (m := m) hko
  have hR0 : 0 < 8 * p ^ 2 - 4 * p - 1 := by nlinarith
  set Rn := (8 * p ^ 2 - 4 * p - 1).toNat with hRndef
  have hRn : (Rn : ℤ) = 8 * p ^ 2 - 4 * p - 1 := Int.toNat_of_nonneg hR0.le
  have hR8 : Rn % 8 = 3 := by
    have hpj : p = 2 * (p / 2) + 1 := by omega
    have : (Rn : ℤ) = 8 * (4 * (p / 2) ^ 2 + 3 * (p / 2)) + 3 := by
      rw [hRn]; nth_rw 1 [hpj]; nth_rw 2 [hpj]; ring
    omega
  have hRodd : Odd Rn := Nat.odd_iff.2 (by omega)
  set T0 := -4 * p ^ 2 + 2 * p - q * (2 * p + 1) with hT0
  have s1 : jacobiSym (P (1 + (24 * m - 8) * k)) Rn = jacobiSym T0 Rn := by
    refine J_congr hRn ?_
    have h2 : (8 * p ^ 2 - 4 * p - 1) ∣ P (1 + 4 * k) + T0 :=
      ⟨-(-4 * p ^ 2 - 2 * p * q - 2 * p - q + 1), by rw [hP14, hT0]; linear_combination (-(-14 * p ^ 2 - 4 * p * q - q ^ 2 + 1)) * e⟩
    have hd := dvd_sub hdvd h2
    rwa [show P (1 + (24 * m - 8) * k) + P (1 + 4 * k) - (P (1 + 4 * k) + T0) = P (1 + (24 * m - 8) * k) - T0 by abel] at hd
  have hneg2 : jacobiSym (-2) Rn = 1 := by
    rw [jacobiSym.at_neg_two hRodd, ZMod.χ₈'_nat_eq_if_mod_eight]; have hR2 : Rn % 2 = 1 := by omega
    simp [hR8, hR2]
  have s2 : jacobiSym T0 Rn = jacobiSym (1 + q * (4 * p + 2)) Rn := by
    rw [show jacobiSym T0 Rn = jacobiSym (-2) Rn * jacobiSym T0 Rn by rw [hneg2, one_mul], ← jacobiSym.mul_left]
    exact J_congr hRn ⟨1, by rw [hT0]; ring⟩
  set qn := q.toNat with hqndef
  have hqn : (qn : ℤ) = q := Int.toNat_of_nonneg (by omega)
  have L41a : jacobiSym q Rn = 1 := by
    rw [← hqn, jacobiSym.quadratic_reciprocity_one_mod_four (by omega) hRodd, hRn]
    exact J_sq_one (x := 2 * p - 1) ⟨2 * q, by rw [hqn]; linear_combination (-2) * e⟩
      ⟨2 * p + 1, -2 * q, by rw [hqn]; linear_combination (-2) * e⟩
  set N := p' - 1 with hN
  have hN0 : 0 < N := by omega
  set Nn := N.toNat with hNndef
  have hNn : (Nn : ℤ) = N := Int.toNat_of_nonneg hN0.le
  have hN4 : Nn % 4 = 1 := by omega
  have hN5 : Nn % 5 = 2 := by omega
  have s4 : jacobiSym (1 + q * (4 * p + 2)) Rn = jacobiSym N Rn := by
    rw [show jacobiSym (1 + q * (4 * p + 2)) Rn = jacobiSym q Rn * jacobiSym (1 + q * (4 * p + 2)) Rn by rw [L41a, one_mul], ← jacobiSym.mul_left]
    exact J_congr hRn ⟨p + 1, by rw [hN, hp']; linear_combination (4 * p + 2) * e⟩
  have s5 : jacobiSym N Rn = jacobiSym (8 * p ^ 2 - 4 * p - 1) Nn := by
    rw [← hNn, jacobiSym.quadratic_reciprocity_one_mod_four hN4 hRodd, hRn]
  have hpq : p = q' - p' := by omega
  have s6 : jacobiSym (8 * p ^ 2 - 4 * p - 1) Nn = jacobiSym 5 Nn * jacobiSym (7 - 4 * q') Nn := by
    rw [← jacobiSym.mul_left]
    exact J_congr hNn ⟨24 * p' - 16 * q' + 28, by rw [hpq, hN]; linear_combination 8 * e'⟩
  have L41b : jacobiSym (7 - 4 * q') Nn = 1 :=
    J_sq_one (x := q' - 2) ⟨-(2 * p' + 2), by rw [hNn, hN]; linear_combination (-1) * e'⟩
      ⟨-(q' + 2), 2 * p' + 2, by rw [hNn, hN]; linear_combination (-1) * e'⟩
  have s7 : jacobiSym 5 Nn = -1 := by
    have h := jacobiSym.quadratic_reciprocity_one_mod_four (a := 5) (b := Nn) (by norm_num) (Nat.odd_iff.2 (by omega))
    push_cast at h; rw [h, jacobiSym.mod_left, show ((Nn : ℤ) % ((5 : ℕ) : ℤ)) = 2 by omega]; norm_num
  rw [s1, s2, s4, s5, s6, L41b, s7]; norm_num

lemma sextic {z s : ℤ} (hz : 1 ≤ z) (hs : 0 ≤ s)
    (h : (2 * z) ^ 6 + 5 * (2 * z) ^ 4 + 6 * (2 * z) ^ 2 + 1 = s ^ 2) : z = 1 := by
  set A := 8 * z ^ 3 + 5 * z with hA
  have hf : s ^ 2 = A ^ 2 - z ^ 2 + 1 := by rw [← h, hA]; ring
  have hA1 : 1 ≤ A := by nlinarith
  have hlo : (A - 1) ^ 2 < s ^ 2 := by rw [hf]; nlinarith
  have hhi : s ^ 2 ≤ A ^ 2 := by rw [hf]; nlinarith
  have h1 : A - 1 < s := by by_contra hc; push Not at hc; nlinarith
  have h2 : s ≤ A := by by_contra hc; push Not at hc; nlinarith
  have hsA : s = A := by omega
  rw [hsA] at hf; nlinarith

lemma three_le_Q_nat (n : ℕ) (hn : 2 ≤ n) : 3 ≤ Q n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · omega
      · have h1 := Q_add_one 1; rw [Q_one, P_one] at h1; push_cast; rw [show (1 : ℤ) + 1 = 2 by norm_num] at h1; omega
    · have := ih h; have h1 := Q_add_one (n : ℤ); have := (pos_nat n).2.1; push_cast; omega

lemma eq_one_of_Q {m : ℤ} (h : Q m = 1 ∨ Q m = -1) : m = 1 ∨ m = -1 ∨ m = 0 := by
  rcases le_or_gt 0 m with hm | hm
  · lift m to ℕ using hm
    rcases Nat.lt_or_ge m 2 with h2 | h2
    · interval_cases m <;> simp
    · have := three_le_Q_nat m h2; omega
  · have hm' : 0 ≤ -m := by omega
    have hq := Q_neg (-m); rw [neg_neg] at hq
    lift (-m) to ℕ using hm' with k hk
    rcases Nat.lt_or_ge k 2 with h2 | h2
    · interval_cases k <;> omega
    · have := three_le_Q_nat k h2
      rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (k : ℤ)) with h3 | h3
      · have hs : sgn (k : ℤ) = 1 := by simp [sgn, h3]
        rw [hs] at hq; omega
      · have hs : sgn (k : ℤ) = -1 := by simp [sgn, h3]
        rw [hs] at hq; omega

lemma P_seven_mul (m : ℤ) :
    P (7 * m) = P m * (7 * Q m ^ 6 + 70 * Q m ^ 4 * P m ^ 2 + 84 * Q m ^ 2 * P m ^ 4 + 8 * P m ^ 6) := by
  rw [show 7 * m = m + (m + (m + (m + (m + (m + m))))) by ring]; simp only [Q_add, P_add]; ring

theorem seven {m : ℤ} (hm : Odd m) (hsq : IsSquare (P (7 * m))) : m = 1 ∨ m = -1 := by
  have e := Q_sq_sub m; rw [sgn_odd hm] at e
  set q := Q m; set p := P m
  set S := 7 * q ^ 6 + 70 * q ^ 4 * p ^ 2 + 84 * q ^ 2 * p ^ 4 + 8 * p ^ 6 with hS
  have hp1 : 1 ≤ p := P_pos_of_odd hm
  have hSpos : 0 < S := by positivity
  have h7 : ¬ (7 : ℤ) ∣ p := by
    rintro ⟨c, hc⟩
    have : q ^ 2 % 7 = 6 := by
      have : q ^ 2 = 7 * (14 * c ^ 2) - 1 := by rw [hc] at e; linear_combination e
      omega
    have : q ^ 2 % 7 = (q % 7) ^ 2 % 7 := by rw [sq, sq, Int.mul_emod]
    have hq7 : 0 ≤ q % 7 ∧ q % 7 < 7 := ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
    obtain ⟨h0, h6⟩ := hq7
    interval_cases hr : q % 7 <;> omega
  have hcop : IsCoprime p S := by
    have hSmod : S = 7 * q ^ 6 + p * (70 * q ^ 4 * p + 84 * q ^ 2 * p ^ 3 + 8 * p ^ 5) := by rw [hS]; ring
    have hq6 : IsCoprime p q := ⟨2 * p, -q, by linear_combination (-1 : ℤ) * e⟩
    have h7p : IsCoprime p 7 := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hd : Int.gcd p 7 ∣ 7 := by exact_mod_cast Int.gcd_dvd_right (a := p) (b := 7)
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).1 hd with h | h
      · exact h
      · exfalso; apply h7; have := Int.gcd_dvd_left (a := p) (b := 7); rw [h] at this; exact_mod_cast this
    rw [hSmod]; exact (h7p.mul_right hq6.pow_right).add_mul_left_right _
  obtain ⟨y, hy⟩ := hsq; rw [P_seven_mul] at hy
  obtain ⟨s0, hs0⟩ := Int.sq_of_isCoprime hcop.symm (by rw [mul_comm, hy, sq])
  have hSsq : S = |s0| ^ 2 := by
    rcases hs0 with h | h
    · rw [h, sq_abs]
    · exfalso; have := sq_nonneg s0; linarith
  have hqne : q ≠ 0 := by rintro hq; rw [hq] at e; nlinarith
  have hf : (2 * |q|) ^ 6 + 5 * (2 * |q|) ^ 4 + 6 * (2 * |q|) ^ 2 + 1 = |s0| ^ 2 := by
    rw [← hSsq, hS]
    have e2 : (2 * |q|) ^ 6 + 5 * (2 * |q|) ^ 4 + 6 * (2 * |q|) ^ 2 + 1 =
        64 * (q ^ 2) ^ 3 + 80 * (q ^ 2) ^ 2 + 24 * q ^ 2 + 1 := by rw [← sq_abs q]; ring
    rw [e2]; linear_combination (4 * p ^ 4 + 44 * p ^ 2 * q ^ 2 + 2 * p ^ 2 + 57 * q ^ 4 + 23 * q ^ 2 + 1) * e
  have hq1 : q = 1 ∨ q = -1 := by
    rcases abs_eq zero_le_one |>.1 (sextic (Int.one_le_abs hqne) (abs_nonneg s0) hf) with h | h <;> simp [h]
  rcases eq_one_of_Q hq1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exfalso; rw [h] at hm; exact absurd hm (by decide)

lemma cor_4_3 {n : ℤ} (h1 : n % 840 = 1) (hsq : IsSquare (P n)) : n = 1 := by
  by_contra hne
  obtain ⟨t, ht⟩ : ∃ t, n - 1 = 840 * t := ⟨(n - 1) / 840, by omega⟩
  have ht0 : t.natAbs ≠ 0 := by omega
  obtain ⟨e, w, hw, hsw⟩ := Nat.exists_eq_pow_mul_and_not_dvd ht0 3 (by norm_num)
  set X : ℤ := 3 ^ e with hX
  have hXodd : X % 2 = 1 := by rw [hX, ← Int.odd_iff]; exact Odd.pow (by decide)
  have hXpos : 0 < X := by positivity
  have hw3 : (w : ℤ) % 3 ≠ 0 := fun h => hw (by exact_mod_cast Int.dvd_of_emod_eq_zero h)
  obtain ⟨w', hw', htw⟩ : ∃ w' : ℤ, w' % 3 ≠ 0 ∧ t = w' * X := by
    rcases Int.natAbs_eq t with h | h
    · exact ⟨w, hw3, by rw [h, hsw]; push_cast; ring⟩
    · exact ⟨-w, by omega, by rw [h, hsw]; push_cast; ring⟩
  have hn : n = 1 + 840 * (w' * X) := by rw [← htw]; omega
  have go (c d : ℕ) (hcd : c * d = 35) (hc : (c * (8 * w') + 8) % 24 = 0)
      (h3d : (d * 3 : ℤ) * X % 12 = 9) (hd0 : 0 < d) :
      ∃ m k : ℤ, n = 1 + (24 * m - 8) * k ∧ 0 < k ∧ k % 12 = 9 := by
    refine ⟨(c * (8 * w') + 8) / 24, d * (3 * X), ?_, by positivity, ?_⟩
    · rw [show 24 * ((c * (8 * w') + 8) / 24) - 8 = c * (8 * w') by omega, hn,
        show (840 : ℤ) = 24 * 35 by norm_num, show (35 : ℤ) = (c : ℤ) * d by exact_mod_cast hcd.symm]; ring
    · simpa [mul_assoc] using h3d
  obtain ⟨m, k, hn_eq, hk0, hk⟩ : ∃ m k : ℤ, n = 1 + (24 * m - 8) * k ∧ 0 < k ∧ k % 12 = 9 := by
    rcases (by omega : X % 4 = 1 ∨ X % 4 = 3) with hX4 | hX4 <;>
      rcases (by omega : (8 * w') % 24 = 8 ∨ (8 * w') % 24 = 16) with hl | hl
    · exact go 5 7 rfl (by omega) (by norm_num; omega) (by decide)
    · exact go 1 35 rfl (by omega) (by norm_num; omega) (by decide)
    · exact go 35 1 rfl (by omega) (by norm_num; omega) (by decide)
    · exact go 7 5 rfl (by omega) (by norm_num; omega) (by decide)
  rw [hn_eq] at hsq
  have hJ := theorem_1_1 (m := m) hk0 hk
  obtain ⟨y, hy⟩ := hsq
  rw [hy, ← sq, jacobiSym.pow_left] at hJ
  nlinarith [sq_nonneg (jacobiSym y (8 * P k ^ 2 - 4 * P k - 1).toNat)]

theorem ljunggren : ∀ x y : ℕ, x ^ 2 + 1 = 2 * y ^ 4 → x = 1 ∨ x = 239 := by
  intro x y h
  have h' : (x : ℤ) ^ 2 - 2 * ((y : ℤ) ^ 2) ^ 2 = -1 := by
    have : ((x ^ 2 + 1 : ℕ) : ℤ) = ((2 * y ^ 4 : ℕ) : ℤ) := by rw [h]
    push_cast at this; linear_combination this
  obtain ⟨n, hodd, hx, hy⟩ := neg_pell_classify (by positivity) (by positivity) h'
  have hsq : IsSquare (P n) := ⟨(y : ℤ), by rw [← hy]; ring⟩
  have hP : n = 1 ∨ n = -1 ∨ n = 7 ∨ n = -7 := by
    rcases sieve hodd hsq with h | h | h | h
    · exact Or.inl (cor_4_3 h hsq)
    · obtain ⟨m, rfl⟩ : ∃ m, n = 7 * m := ⟨n / 7, by omega⟩
      rcases seven (by rcases hodd with ⟨j, hj⟩; exact Int.odd_iff.2 (by omega)) hsq with rfl | rfl <;> simp
    · obtain ⟨m, rfl⟩ : ∃ m, n = 7 * m := ⟨n / 7, by omega⟩
      rcases seven (by rcases hodd with ⟨j, hj⟩; exact Int.odd_iff.2 (by omega)) hsq with rfl | rfl <;> simp
    · have := cor_4_3 (by omega : (-n) % 840 = 1) (by rwa [P_neg, sgn_odd hodd, neg_mul, one_mul, neg_neg])
      omega
  have hQ7 : Q 7 = 239 := by
    simp only [show (7 : ℤ) = 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by norm_num, Q_add_one, P_add_one, Q_zero, P_zero]
    norm_num
  have hs1 := sgn_odd (show Odd (1 : ℤ) by decide)
  have hs7 := sgn_odd (show Odd (7 : ℤ) by decide)
  rcases hP with rfl | rfl | rfl | rfl
  · left; rw [Q_one] at hx; exact_mod_cast hx
  · exfalso; rw [Q_neg, hs1, Q_one] at hx; omega
  · right; rw [hQ7] at hx; exact_mod_cast hx
  · exfalso; rw [Q_neg, hs7, hQ7] at hx; omega

lemma odd_pair_first_eq_one {n : ℕ} (ho : Odd n) (hn : n.IsRefactorable) (hs : (n + 1).IsRefactorable) :
    n = 1 := by
  have hn0 : n ≠ 0 := by have := hn.pos; omega
  have hcount : Odd n.divisors.card := ho.of_dvd_nat hn.2
  have hexp (p : ℕ) (hp : p ∈ n.primeFactors) : Even (n.factorization p) := by
    have hd : n.factorization p + 1 ∣ n.divisors.card := by
      rw [Nat.card_divisors hn0]; exact Finset.dvd_prod_of_mem _ hp
    exact Nat.even_iff.mpr (by have := Nat.odd_iff.mp (hcount.of_dvd_nat hd); omega)
  have hsq : IsSquare n := by
    rw [← Nat.prod_factorization_pow_eq_self hn0, Finsupp.prod]
    exact Finset.isSquare_prod _ fun p hp =>
      let ⟨k, hk⟩ := hexp p (by simpa using hp); ⟨p ^ k, by rw [hk, pow_add]⟩
  obtain ⟨x, hx⟩ := hsq.exists_sq
  have hxo : Odd x := (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp (hx ▸ ho)
  have hy4 : ∃ y : ℕ, x ^ 2 + 1 = 2 * y ^ 4 := by
    obtain ⟨t, ht⟩ := hxo; let m := 2 * (t * (t + 1)) + 1
    have oddm : Odd m := ⟨t * (t + 1), rfl⟩
    have m0 : m ≠ 0 := by dsimp [m]; omega
    have split : x ^ 2 + 1 = 2 * m := by rw [ht]; dsimp [m]; ring
    have tau : m.divisors.card ∣ m := by
      have h := (by simpa [hx] using hs : (x ^ 2 + 1).IsRefactorable).2
      rw [split, oddm.coprime_two_left.card_divisors_mul, show (2 : ℕ).divisors.card = 2 by decide] at h
      exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h
    have allDiv (d : ℕ) (hd : d ∣ m) : d % 4 = 1 := by
      have hd0 : d ≠ 0 := fun h => m0 (by simp [h] at hd)
      have primes (p : ℕ) (hp : p ∈ d.primeFactors) : (p : ZMod 4) = 1 := by
        have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
        have pm := (Nat.dvd_of_mem_primeFactors hp).trans hd
        have sq : (x : ZMod p) ^ 2 + 1 = 0 := by
          exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr (split ▸ pm.trans (dvd_mul_left m 2))
        have h3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one (eq_neg_of_add_eq_zero_left sq)
        have po := Nat.odd_iff.mp (oddm.of_dvd_nat pm)
        simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by change p % 4 = 1; omega : p ≡ 1 [MOD 4])
      have hm : (d : ZMod 4) = 1 := calc
        _ = ∏ p ∈ d.primeFactors, (p : ZMod 4) ^ d.factorization p := by
          exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 4) (Nat.prod_primeFactors_pow_factorization hd0)
        _ = 1 := Finset.prod_eq_one fun p hp => by rw [primes p hp, one_pow]
      exact (ZMod.natCast_eq_natCast_iff d 1 4).mp (by simpa using hm)
    refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / 4), ?_⟩
    rw [split, ← Finset.prod_pow]; apply congrArg (2 * ·)
    calc m = _ := Nat.prod_primeFactors_pow_factorization m0
         _ = _ := Finset.prod_congr rfl fun p hp => by
           have hd : m.factorization p + 1 ∣ m.divisors.card := by
             rw [Nat.card_divisors m0]; exact Finset.dvd_prod_of_mem _ hp
           have := allDiv _ (hd.trans tau); rw [← pow_mul]; congr 1; omega
  obtain ⟨y, hy⟩ := hy4
  rcases ljunggren x y hy with h | h
  · simpa [h] using hx
  · have hnval : n = 57121 := by norm_num [h] at hx; exact hx
    exact False.elim ((by decide +kernel : ¬ Nat.IsRefactorable 57122) (by simpa [hnval] using hs))

end Zel

theorem OMA.solution : type_of% @RefactorableNumber.no_three_consecutive_refactorable := by
  intro n ⟨hn, hn1, hn2⟩
  rcases Nat.even_or_odd n with he | ho
  · have hsmall := Zel.odd_pair_first_eq_one (he.add_odd (by decide)) hn1 (by simpa [Nat.add_assoc] using hn2)
    have := hn.pos; omega
  · exact (by decide : ¬ Nat.IsRefactorable 3) (by simpa [Zel.odd_pair_first_eq_one ho hn hn1] using hn2)
