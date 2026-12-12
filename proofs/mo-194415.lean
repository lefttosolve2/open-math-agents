import OMAStatements.S_mo_194415
import Mathlib

namespace OMA.W2661
open OMA.S_mo_194415

theorem mem_lt {z y : ℕ} (h : memHF z y = true) : z < y := by
  unfold memHF at h
  have h2 := Nat.ge_two_pow_of_testBit h
  exact lt_of_lt_of_le (Nat.lt_two_pow_self) h2

theorem ext {x y : ℕ} (h : ∀ a, memHF a x = memHF a y) : x = y := Nat.eq_of_testBit_eq h

theorem ext' {x y : ℕ} (h : ∀ a, memHF a x = true ↔ memHF a y = true) : x = y :=
  ext (fun a => Bool.eq_iff_iff.mpr (h a))

theorem mem_zero (a : ℕ) : memHF a 0 = false := Nat.zero_testBit a

theorem mem_or (a x y : ℕ) :
    memHF a (x ||| y) = true ↔ memHF a x = true ∨ memHF a y = true := by
  simp [memHF]

theorem mem_two_pow (a x : ℕ) : memHF a (2 ^ x) = true ↔ a = x := by
  simp [memHF, Nat.testBit_two_pow, eq_comm]

theorem mem_pair (x y a : ℕ) : memHF a (pairHF x y) = true ↔ a = x ∨ a = y := by
  unfold pairHF; rw [mem_or, mem_two_pow, mem_two_pow]

theorem mem_unionAux (x a : ℕ) : ∀ m, memHF a (unionHFAux x m) = true ↔
    ∃ y, y < m ∧ memHF y x = true ∧ memHF a y = true
  | 0 => by simp [unionHFAux, mem_zero]
  | m+1 => by
    simp only [unionHFAux]
    split_ifs with h
    · rw [mem_or, mem_unionAux x a m]
      constructor
      · rintro (⟨y, hy, h1, h2⟩ | h2)
        · exact ⟨y, by omega, h1, h2⟩
        · exact ⟨m, by omega, h, h2⟩
      · rintro ⟨y, hy, h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hlt | rfl
        · exact Or.inl ⟨y, hlt, h1, h2⟩
        · exact Or.inr h2
    · rw [mem_unionAux x a m]
      constructor
      · rintro ⟨y, hy, h1, h2⟩; exact ⟨y, by omega, h1, h2⟩
      · rintro ⟨y, hy, h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hlt | rfl
        · exact ⟨y, hlt, h1, h2⟩
        · exact absurd h1 h

theorem mem_union (x a : ℕ) : memHF a (unionHF x) = true ↔
    ∃ y, memHF y x = true ∧ memHF a y = true := by
  unfold unionHF; rw [mem_unionAux]
  exact ⟨fun ⟨y, _, h1, h2⟩ => ⟨y, h1, h2⟩, fun ⟨y, h1, h2⟩ => ⟨y, mem_lt h1, h1, h2⟩⟩

theorem mem_diff (x y a : ℕ) : memHF a (diffHF x y) = true ↔
    memHF a x = true ∧ memHF a y = false := by
  unfold diffHF memHF; rw [Nat.testBit_bitwise (by rfl)]; simp

theorem mem_vnOrd : ∀ n z, memHF z (vnOrd n) = true ↔ ∃ k, k < n ∧ z = vnOrd k
  | 0, z => by simp [vnOrd, mem_zero]
  | n+1, z => by
    simp only [vnOrd]; rw [mem_or, mem_two_pow, mem_vnOrd n z]
    constructor
    · rintro (⟨k, hk, rfl⟩ | rfl)
      · exact ⟨k, by omega, rfl⟩
      · exact ⟨n, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
      · exact Or.inl ⟨k, h, rfl⟩
      · exact Or.inr rfl

theorem vnOrd_lt {m n : ℕ} (h : m < n) : vnOrd m < vnOrd n :=
  mem_lt ((mem_vnOrd n _).mpr ⟨m, h, rfl⟩)

theorem vnOrd_inj {m n : ℕ} (h : vnOrd m = vnOrd n) : m = n := by
  rcases lt_trichotomy m n with h1 | h1 | h1
  · exact absurd h (vnOrd_lt h1).ne
  · exact h1
  · exact absurd h (vnOrd_lt h1).ne'

theorem union_vnOrd_succ (n : ℕ) : unionHF (vnOrd (n+1)) = vnOrd n := by
  apply ext'; intro a
  rw [mem_union, mem_vnOrd]
  constructor
  · rintro ⟨y, hy, ha⟩
    obtain ⟨k, hk, rfl⟩ := (mem_vnOrd _ _).mp hy
    obtain ⟨j, hj, rfl⟩ := (mem_vnOrd _ _).mp ha
    exact ⟨j, by omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨vnOrd n, (mem_vnOrd _ _).mpr ⟨n, by omega, rfl⟩, (mem_vnOrd _ _).mpr ⟨j, hj, rfl⟩⟩

theorem part1 :
    ((∀ x y : Nat, (∀ a : Nat, memHF a x = memHF a y) → x = y) ∧
      (∀ a : Nat, memHF a 0 = false) ∧
      (∀ x y a : Nat, memHF a (pairHF x y) = true ↔ a = x ∨ a = y) ∧
      (∀ x a : Nat, memHF a (unionHF x) = true ↔ ∃ y : Nat, memHF y x = true ∧ memHF a y = true) ∧
      (∀ x y a : Nat, memHF a (diffHF x y) = true ↔ memHF a x = true ∧ memHF a y = false) ∧
      (∀ z y : Nat, memHF z y = true → z < y) ∧
      (∀ m n : Nat, vnOrd m = vnOrd n → m = n) ∧
      (∀ n z : Nat, memHF z (vnOrd n) = true ↔ ∃ k : Nat, k < n ∧ z = vnOrd k) ∧
      (∀ n : Nat, unionHF (vnOrd (n + 1)) = vnOrd n)) :=
  ⟨fun _ _ h => ext h, mem_zero, mem_pair, mem_union, mem_diff, fun _ _ h => mem_lt h,
    fun _ _ h => vnOrd_inj h, mem_vnOrd, union_vnOrd_succ⟩


/-! ### Part 2 : simulation -/

def sing (x : ℕ) : ℕ := pairHF x x

theorem mem_sing (x a : ℕ) : memHF a (sing x) = true ↔ a = x := by
  unfold sing; rw [mem_pair]; simp

theorem union_sing (x : ℕ) : unionHF (sing x) = x := by
  apply ext'; intro a
  rw [mem_union]
  constructor
  · rintro ⟨y, hy, ha⟩
    rw [mem_sing] at hy; rw [← hy]; exact ha
  · intro ha; exact ⟨x, (mem_sing x x).mpr rfl, ha⟩

theorem union_pair_sing (X q : ℕ) : unionHF (pairHF X (sing q)) = X ||| 2 ^ q := by
  apply ext'; intro a
  rw [mem_union, mem_or, mem_two_pow]
  constructor
  · rintro ⟨y, hy, ha⟩
    rcases (mem_pair _ _ _).mp hy with rfl | rfl
    · exact Or.inl ha
    · exact Or.inr ((mem_sing _ _).mp ha)
  · rintro (ha | rfl)
    · exact ⟨X, (mem_pair _ _ _).mpr (Or.inl rfl), ha⟩
    · exact ⟨sing a, (mem_pair _ _ _).mpr (Or.inr rfl), (mem_sing _ _).mpr rfl⟩

theorem sing_inj {x y : ℕ} (h : sing x = sing y) : x = y := by
  have h1 := (mem_sing x x).mpr rfl
  rw [h, mem_sing] at h1; exact h1

def img (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => img f n ||| 2 ^ f n

theorem mem_img (f : ℕ → ℕ) (a : ℕ) : ∀ n, memHF a (img f n) = true ↔ ∃ j, j < n ∧ a = f j
  | 0 => by simp [img, mem_zero]
  | n+1 => by
    simp only [img]; rw [mem_or, mem_two_pow, mem_img f a n]
    constructor
    · rintro (⟨k, hk, rfl⟩ | rfl)
      · exact ⟨k, by omega, rfl⟩
      · exact ⟨n, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
      · exact Or.inl ⟨k, h, rfl⟩
      · exact Or.inr rfl

theorem mem_collect (y a : ℕ) : ∀ (k : ℕ) (f : (j : ℕ) → j < k → ℕ),
    memHF a (collectImage y k f) = true ↔ ∃ j, ∃ h : j < k, memHF j y = true ∧ a = f j h
  | 0, f => by simp [collectImage, mem_zero]
  | k+1, f => by
    simp only [collectImage]
    split_ifs with hm
    · rw [mem_or, mem_two_pow, mem_collect y a k]
      constructor
      · rintro (⟨j, hj, h1, h2⟩ | h2)
        · exact ⟨j, by omega, h1, h2⟩
        · exact ⟨k, by omega, hm, h2⟩
      · rintro ⟨j, hj, h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact Or.inl ⟨j, hlt, h1, h2⟩
        · subst heq; exact Or.inr h2
    · rw [mem_collect y a k]
      constructor
      · rintro ⟨j, hj, h1, h2⟩; exact ⟨j, by omega, h1, h2⟩
      · rintro ⟨j, hj, h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact ⟨j, hlt, h1, h2⟩
        · subst heq; exact absurd h1 hm

theorem tag_ne_vnOrd (y m : ℕ) : sing (sing y) ≠ vnOrd m := by
  intro h
  have h1 : memHF (sing y) (vnOrd m) = true := by rw [← h, mem_sing]
  obtain ⟨k, hk, _⟩ := (mem_vnOrd _ _).mp h1
  have h2 : memHF 0 (sing (sing y)) = true := by
    rw [h]; exact (mem_vnOrd _ _).mpr ⟨0, by omega, rfl⟩
  rw [mem_sing] at h2
  have h3 := (mem_sing y y).mpr rfl
  rw [← h2, mem_zero] at h3; exact Bool.noConfusion h3

/-- the tagged pair recording the value at stage `j` -/
def Pf (fv : ℕ → ℕ) (j : ℕ) : ℕ := pairHF (sing (sing (vnOrd j))) (vnOrd (fv j))

theorem Pf_inj (fv : ℕ → ℕ) {i j : ℕ} (h : Pf fv i = Pf fv j) : i = j := by
  have h1 : memHF (sing (sing (vnOrd i))) (Pf fv i) = true :=
    (mem_pair _ _ _).mpr (Or.inl rfl)
  rw [h] at h1
  rcases (mem_pair _ _ _).mp h1 with h2 | h2
  · exact vnOrd_inj (sing_inj (sing_inj h2))
  · exact absurd h2 (tag_ne_vnOrd _ _)

def ex1 (S : ℕ) : ℕ :=
  unionHF (diffHF (unionHF S) (unionHF (diffHF S (sing (unionHF S)))))

def ex2 (y p : ℕ) : ℕ := unionHF (diffHF p (sing (sing (sing y))))

theorem ex2_Pf (fv : ℕ → ℕ) (n : ℕ) : ex2 (vnOrd n) (Pf fv n) = vnOrd (fv n) := by
  unfold ex2
  have : diffHF (Pf fv n) (sing (sing (sing (vnOrd n)))) = sing (vnOrd (fv n)) := by
    apply ext'; intro a
    rw [mem_diff, mem_sing, Pf, mem_pair, Bool.eq_false_iff, Ne, mem_sing]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 h2
      · exact h1
    · rintro rfl
      exact ⟨Or.inr rfl, fun h => tag_ne_vnOrd _ _ h.symm⟩
  rw [this, union_sing]

/-- the chain `{Pf j : j < n}` -/
def Ch (fv : ℕ → ℕ) (n : ℕ) : ℕ := img (Pf fv) n

theorem Ch_ne (fv : ℕ → ℕ) {j n : ℕ} (h : j < n) : Ch fv j ≠ Ch fv n := by
  intro he
  have h1 : memHF (Pf fv j) (Ch fv n) = true := (mem_img _ _ _).mpr ⟨j, h, rfl⟩
  rw [← he] at h1
  obtain ⟨i, hi, h2⟩ := (mem_img _ _ _).mp h1
  have := Pf_inj fv h2
  omega

theorem union_chainSet (fv : ℕ → ℕ) (n S : ℕ)
    (hS : ∀ a, memHF a S = true ↔ ∃ j, j < n ∧ a = Ch fv (j+1)) : unionHF S = Ch fv n := by
  apply ext'; intro a
  rw [mem_union]
  unfold Ch
  rw [mem_img]
  constructor
  · rintro ⟨y, hy, ha⟩
    obtain ⟨j, hj, rfl⟩ := (hS y).mp hy
    obtain ⟨i, hi, rfl⟩ := (mem_img _ _ _).mp ha
    exact ⟨i, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨Ch fv (i+1), (hS _).mpr ⟨i, hi, rfl⟩, (mem_img _ _ _).mpr ⟨i, by omega, rfl⟩⟩

theorem diff_Ch (fv : ℕ → ℕ) (n : ℕ) : diffHF (Ch fv (n+1)) (Ch fv n) = sing (Pf fv n) := by
  apply ext'; intro a
  rw [mem_diff, mem_sing, Bool.eq_false_iff, Ne]
  unfold Ch
  rw [mem_img, mem_img]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, h2⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · exact absurd ⟨j, h, rfl⟩ h2
    · rw [h]
  · rintro rfl
    refine ⟨⟨n, by omega, rfl⟩, ?_⟩
    rintro ⟨j, hj, h⟩
    have := Pf_inj fv h
    omega

theorem ex1_chainSet (fv : ℕ → ℕ) (n S : ℕ)
    (hS : ∀ a, memHF a S = true ↔ ∃ j, j < n + 1 ∧ a = Ch fv (j+1)) : ex1 S = Pf fv n := by
  unfold ex1
  have hU : unionHF S = Ch fv (n+1) := union_chainSet fv (n+1) S hS
  have hU2 : unionHF (diffHF S (sing (unionHF S))) = Ch fv n := by
    apply union_chainSet fv n
    intro a
    rw [mem_diff, hS, hU, Bool.eq_false_iff, Ne, mem_sing]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, h2⟩
      refine ⟨j, ?_, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
      · exact h
      · rw [h] at h2; exact absurd rfl h2
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, by omega, rfl⟩, Ch_ne fv (by omega)⟩
  rw [hU] at hU2
  rw [hU, hU2, diff_Ch, union_sing]

theorem main_chain (B : ℕ) (σ : ℕ → ℕ → ℕ) (fv : ℕ → ℕ) (h0 : B = vnOrd (fv 0))
    (hs : ∀ n, σ (vnOrd n) (vnOrd (fv n)) = vnOrd (fv (n+1))) (G : ℕ → ℕ → ℕ)
    (hG : ∀ y S, G y S = unionHF (pairHF (unionHF S) (sing (pairHF (sing (sing y))
      (if memHF 0 y = true then σ (unionHF y) (ex2 (unionHF y) (ex1 S)) else B))))) :
    ∀ n, evalEpsRec G (vnOrd n) = Ch fv (n+1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    rw [evalEpsRec]
    have hS : ∀ a, memHF a (collectImage (vnOrd n) (vnOrd n) (fun j _ => evalEpsRec G j)) = true ↔
        ∃ j, j < n ∧ a = Ch fv (j+1) := by
      intro a
      rw [mem_collect]
      constructor
      · rintro ⟨j, hj, h1, rfl⟩
        obtain ⟨i, hi, rfl⟩ := (mem_vnOrd _ _).mp h1
        exact ⟨i, hi, IH i hi⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨vnOrd i, vnOrd_lt hi, (mem_vnOrd _ _).mpr ⟨i, hi, rfl⟩, (IH i hi).symm⟩
    generalize collectImage (vnOrd n) (vnOrd n) (fun j _ => evalEpsRec G j) = S at hS
    rw [hG, union_pair_sing, union_chainSet fv n S hS]
    have key : (if memHF 0 (vnOrd n) = true then σ (unionHF (vnOrd n))
        (ex2 (unionHF (vnOrd n)) (ex1 S)) else B) = vnOrd (fv n) := by
      cases n with
      | zero =>
        rw [if_neg]
        · exact h0
        · show ¬ memHF 0 0 = true
          rw [mem_zero]; exact Bool.noConfusion
      | succ m =>
        rw [if_pos ((mem_vnOrd (m+1) 0).mpr ⟨0, Nat.succ_pos m, rfl⟩), union_vnOrd_succ,
          ex1_chainSet fv m S hS, ex2_Pf, hs]
    rw [key]
    rfl

theorem outer_val (B : ℕ) (fv : ℕ → ℕ) (h0 : B = vnOrd (fv 0)) (H : ℕ → ℕ)
    (hH : ∀ n, H (vnOrd n) = Ch fv (n+1)) (n : ℕ) :
    (if memHF 0 (vnOrd n) = true then
      ex2 (vnOrd n) (unionHF (diffHF (H (vnOrd n)) (H (unionHF (vnOrd n))))) else B)
      = vnOrd (fv n) := by
  cases n with
  | zero =>
    rw [if_neg]
    · exact h0
    · show ¬ memHF 0 0 = true
      rw [mem_zero]; exact Bool.noConfusion
  | succ m =>
    rw [if_pos ((mem_vnOrd (m+1) 0).mpr ⟨0, Nat.succ_pos m, rfl⟩), union_vnOrd_succ, hH, hH, diff_Ch,
      union_sing, ex2_Pf]

/-! term combinators -/

def tPair {k : ℕ} (a b : PRSet k) : PRSet k :=
  PRSet.comp PRSet.pair (fun j => if j.1 = 0 then a else b)
def tUnion {k : ℕ} (a : PRSet k) : PRSet k := PRSet.comp PRSet.union (fun _ => a)
def tDiff {k : ℕ} (a b : PRSet k) : PRSet k :=
  PRSet.comp PRSet.diff (fun j => if j.1 = 0 then a else b)
def tCond {k : ℕ} (a b c d : PRSet k) : PRSet k :=
  PRSet.comp PRSet.cond (fun j => if j.1 = 0 then a else if j.1 = 1 then b
    else if j.1 = 2 then c else d)
def tSing {k : ℕ} (a : PRSet k) : PRSet k := tPair a a
def tEx1 {k : ℕ} (S : PRSet k) : PRSet k :=
  tUnion (tDiff (tUnion S) (tUnion (tDiff S (tSing (tUnion S)))))
def tEx2 {k : ℕ} (y p : PRSet k) : PRSet k := tUnion (tDiff p (tSing (tSing (tSing y))))

theorem ev_tPair {k : ℕ} (a b : PRSet k) (v : Fin k → ℕ) :
    evalPRSet (tPair a b) v = pairHF (evalPRSet a v) (evalPRSet b v) := by
  simp [tPair, evalPRSet]
theorem ev_tUnion {k : ℕ} (a : PRSet k) (v : Fin k → ℕ) :
    evalPRSet (tUnion a) v = unionHF (evalPRSet a v) := by
  simp [tUnion, evalPRSet]
theorem ev_tDiff {k : ℕ} (a b : PRSet k) (v : Fin k → ℕ) :
    evalPRSet (tDiff a b) v = diffHF (evalPRSet a v) (evalPRSet b v) := by
  simp [tDiff, evalPRSet]
theorem ev_tCond {k : ℕ} (a b c d : PRSet k) (v : Fin k → ℕ) :
    evalPRSet (tCond a b c d) v = if memHF (evalPRSet a v) (evalPRSet b v) = true
      then evalPRSet c v else evalPRSet d v := by
  simp [tCond, evalPRSet]
theorem ev_tSing {k : ℕ} (a : PRSet k) (v : Fin k → ℕ) :
    evalPRSet (tSing a) v = sing (evalPRSet a v) := by
  simp [tSing, ev_tPair, sing]
theorem ev_tEx1 {k : ℕ} (a : PRSet k) (v : Fin k → ℕ) :
    evalPRSet (tEx1 a) v = ex1 (evalPRSet a v) := by
  simp [tEx1, ex1, ev_tUnion, ev_tDiff, ev_tSing]
theorem ev_tEx2 {k : ℕ} (a b : PRSet k) (v : Fin k → ℕ) :
    evalPRSet (tEx2 a b) v = ex2 (evalPRSet a v) (evalPRSet b v) := by
  simp [tEx2, ex2, ev_tUnion, ev_tDiff, ev_tSing]
theorem ev_proj {k : ℕ} (i : Fin k) (v : Fin k → ℕ) : evalPRSet (PRSet.proj i) v = v i := by
  simp [evalPRSet]
theorem ev_empty {k : ℕ} (v : Fin k → ℕ) : evalPRSet (PRSet.empty k) v = 0 := by
  simp [evalPRSet]
theorem ev_comp {k m : ℕ} (g : PRSet m) (hs : Fin m → PRSet k) (v : Fin k → ℕ) :
    evalPRSet (PRSet.comp g hs) v = evalPRSet g (fun j => evalPRSet (hs j) v) := by
  simp [evalPRSet]

def tStepG {k : ℕ} (Fb : PRSet k) (Fs : PRSet (k+2)) : PRSet (k+2) :=
  tUnion (tPair (tUnion (PRSet.proj ⟨k+1, by omega⟩))
    (tSing (tPair (tSing (tSing (PRSet.proj ⟨k, by omega⟩)))
      (tCond (PRSet.empty _) (PRSet.proj ⟨k, by omega⟩)
        (PRSet.comp Fs (fun i => if h : i.1 < k then PRSet.proj ⟨i.1, by omega⟩
          else if i.1 = k then tUnion (PRSet.proj ⟨k, by omega⟩)
          else tEx2 (tUnion (PRSet.proj ⟨k, by omega⟩)) (tEx1 (PRSet.proj ⟨k+1, by omega⟩))))
        (PRSet.comp Fb (fun i => PRSet.proj ⟨i.1, by omega⟩))))))

theorem ev_tStepG {k : ℕ} (Fb : PRSet k) (Fs : PRSet (k+2)) (w : Fin (k+2) → ℕ) :
    evalPRSet (tStepG Fb Fs) w =
      unionHF (pairHF (unionHF (w ⟨k+1, by omega⟩)) (sing (pairHF (sing (sing (w ⟨k, by omega⟩)))
      (if memHF 0 (w ⟨k, by omega⟩) = true then
        evalPRSet Fs (fun i => if h : i.1 < k then w ⟨i.1, by omega⟩
          else if i.1 = k then unionHF (w ⟨k, by omega⟩)
          else ex2 (unionHF (w ⟨k, by omega⟩)) (ex1 (w ⟨k+1, by omega⟩)))
       else evalPRSet Fb (fun i => w ⟨i.1, by omega⟩))))) := by
  unfold tStepG
  rw [ev_tUnion, ev_tPair, ev_tUnion, ev_tSing, ev_tPair, ev_tSing, ev_tSing, ev_tCond,
    ev_empty, ev_proj, ev_proj, ev_comp, ev_comp]
  have e1 : (fun j : Fin (k+2) => evalPRSet (if h : j.1 < k then PRSet.proj ⟨j.1, by omega⟩
          else if j.1 = k then tUnion (PRSet.proj ⟨k, by omega⟩)
          else tEx2 (tUnion (PRSet.proj ⟨k, by omega⟩)) (tEx1 (PRSet.proj ⟨k+1, by omega⟩))) w)
      = (fun i : Fin (k+2) => if h : i.1 < k then w ⟨i.1, by omega⟩
          else if i.1 = k then unionHF (w ⟨k, by omega⟩)
          else ex2 (unionHF (w ⟨k, by omega⟩)) (ex1 (w ⟨k+1, by omega⟩))) := by
    funext j
    split_ifs
    · rw [ev_proj]
    · rw [ev_tUnion, ev_proj]
    · rw [ev_tEx2, ev_tUnion, ev_tEx1, ev_proj, ev_proj]
  have e2 : (fun j : Fin k => evalPRSet (PRSet.proj (⟨j.1, by omega⟩ : Fin (k+2))) w)
      = (fun i : Fin k => w ⟨i.1, by omega⟩) := by
    funext j; rw [ev_proj]
  rw [e1, e2]

def tPrec {k : ℕ} (Fb : PRSet k) (Fs : PRSet (k+2)) : PRSet (k+1) :=
  tCond (PRSet.empty _) (PRSet.proj ⟨k, by omega⟩)
    (tEx2 (PRSet.proj ⟨k, by omega⟩) (tUnion (tDiff (PRSet.epsRec (tStepG Fb Fs))
      (PRSet.comp (PRSet.epsRec (tStepG Fb Fs))
        (fun i => if h : i.1 < k then PRSet.proj ⟨i.1, by omega⟩
          else tUnion (PRSet.proj ⟨k, by omega⟩))))))
    (PRSet.comp Fb (fun i => PRSet.proj ⟨i.1, by omega⟩))

theorem ev_epsRec {k : ℕ} (g : PRSet (k+2)) (w : Fin (k+1) → ℕ) :
    evalPRSet (PRSet.epsRec g) w = evalEpsRec
        (fun y recSet =>
          evalPRSet g (fun i =>
            if h : i.1 < k then w ⟨i.1, Nat.lt_succ_of_lt h⟩
            else if i.1 = k then y
            else recSet))
        (w ⟨k, Nat.lt_succ_self k⟩) := by
  simp [evalPRSet]

theorem ev_tPrec {k : ℕ} (base : PRNat k) (step : PRNat (k+2)) (Fb : PRSet k) (Fs : PRSet (k+2))
    (hb : ∀ v : Fin k → ℕ, evalPRSet Fb (fun i => vnOrd (v i)) = vnOrd (evalPRNat base v))
    (hs : ∀ v : Fin (k+2) → ℕ, evalPRSet Fs (fun i => vnOrd (v i)) = vnOrd (evalPRNat step v))
    (v : Fin (k+1) → ℕ) :
    evalPRSet (tPrec Fb Fs) (fun i => vnOrd (v i)) = vnOrd (evalPRNat (PRNat.prec base step) v) := by
  have hev : evalPRNat (PRNat.prec base step) v = evalPRNatRec (evalPRNat base) (evalPRNat step)
        (fun i => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (v ⟨k, Nat.lt_succ_self k⟩) := by
    simp [evalPRNat]
  rw [hev]
  generalize hv0 : (fun i : Fin k => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) = v0
  have hB : evalPRSet Fb (fun i : Fin k => vnOrd (v ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
      = vnOrd (evalPRNatRec (evalPRNat base) (evalPRNat step) v0 0) := by
    rw [← hv0]; exact hb _
  -- the chain values
  have hH : ∀ (y : ℕ) (m : ℕ), y = vnOrd m →
      evalPRSet (PRSet.epsRec (tStepG Fb Fs))
        (fun i : Fin (k+1) => if h : i.1 < k then vnOrd (v ⟨i.1, by omega⟩) else y)
      = Ch (evalPRNatRec (evalPRNat base) (evalPRNat step) v0) (m+1) := by
    intro y m hy
    rw [ev_epsRec]
    have hlast : (if h : k < k then vnOrd (v ⟨k, by omega⟩) else y) = y := by
      rw [dif_neg (lt_irrefl k)]
    simp only [hlast]
    rw [hy]
    refine main_chain (vnOrd (evalPRNatRec (evalPRNat base) (evalPRNat step) v0 0))
      (fun a b => evalPRSet Fs (fun i : Fin (k+2) => if h : i.1 < k then vnOrd (v ⟨i.1, by omega⟩)
          else if i.1 = k then a else b)) _ rfl ?_ _ ?_ m
    · intro n
      have : (fun i : Fin (k+2) => if h : i.1 < k then vnOrd (v ⟨i.1, by omega⟩)
          else if i.1 = k then vnOrd n
          else vnOrd (evalPRNatRec (evalPRNat base) (evalPRNat step) v0 n))
          = (fun i : Fin (k+2) => vnOrd ((fun i : Fin (k+2) =>
              if h : i.1 < k then v0 ⟨i.1, h⟩ else if i.1 = k then n
              else evalPRNatRec (evalPRNat base) (evalPRNat step) v0 n) i)) := by
        funext i
        rw [← hv0]
        by_cases h1 : i.1 < k
        · simp only [dif_pos h1]
        · by_cases h2 : i.1 = k
          · simp only [dif_neg h1, if_pos h2]
          · simp only [dif_neg h1, if_neg h2]
      rw [this, hs]
      rfl
    · intro y S
      rw [ev_tStepG]
      rw [← hB]
      simp
      have e : ∀ (a b : ℕ), (fun i : Fin (k+2) => if h : i.1 < k then
          if h_1 : i.1 < k then if h_2 : i.1 < k then vnOrd (v ⟨i.1, by omega⟩) else vnOrd m
          else if i.1 = k then y else S
          else if i.1 = k then a else b)
          = (fun i : Fin (k+2) => if h : i.1 < k then vnOrd (v ⟨i.1, by omega⟩)
            else if i.1 = k then a else b) := by
        intro a b; funext i; by_cases h : i.1 < k <;> simp [h]
      rw [e]
  unfold tPrec
  rw [ev_tCond, ev_empty, ev_proj, ev_tEx2, ev_proj, ev_tUnion, ev_tDiff, ev_comp, ev_comp]
  have e1 : (fun j : Fin (k+1) => evalPRSet (if h : j.1 < k then PRSet.proj ⟨j.1, by omega⟩
          else tUnion (PRSet.proj ⟨k, by omega⟩)) (fun i : Fin (k+1) => vnOrd (v i)))
      = (fun i : Fin (k+1) => if h : i.1 < k then vnOrd (v ⟨i.1, by omega⟩)
          else unionHF (vnOrd (v ⟨k, by omega⟩))) := by
    funext j
    split_ifs
    · rw [ev_proj]
    · rw [ev_tUnion, ev_proj]
  have e2 : (fun i : Fin (k+1) => vnOrd (v i)) = (fun i : Fin (k+1) =>
      if h : i.1 < k then vnOrd (v ⟨i.1, by omega⟩) else vnOrd (v ⟨k, by omega⟩)) := by
    funext i
    split_ifs with h
    · rfl
    · have : i = ⟨k, by omega⟩ := Fin.ext (show i.1 = k by have := i.2; omega)
      rw [this]
  have e3 : (fun j : Fin k => evalPRSet (PRSet.proj (⟨j.1, by omega⟩ : Fin (k+1)))
      (fun i : Fin (k+1) => vnOrd (v i)))
      = (fun i : Fin k => vnOrd (v ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) := by
    funext j; rw [ev_proj]
  rw [e1, e3, hB]
  conv_lhs => rw [e2]
  exact outer_val _ _ rfl (fun y => evalPRSet (PRSet.epsRec (tStepG Fb Fs))
    (fun i => if h : i.1 < k then vnOrd (v ⟨i.1, by omega⟩) else y)) (fun n => hH _ n rfl)
    (v ⟨k, by omega⟩)

/-! ### Part 3 : Ackermann bound -/

theorem ack_eq : ∀ m n, OMA.S_mo_194415.ack m n = _root_.ack m n
  | 0, n => by rw [OMA.S_mo_194415.ack, _root_.ack_zero]
  | m+1, 0 => by rw [OMA.S_mo_194415.ack, _root_.ack_succ_zero, ack_eq m 1]
  | m+1, n+1 => by
    rw [OMA.S_mo_194415.ack, _root_.ack_succ_succ, ack_eq (m+1) n, ack_eq m]

theorem le_maxTuple : ∀ {k : ℕ} (v : Fin k → ℕ) (i : Fin k), v i ≤ maxTuple v
  | 0, _, i => i.elim0
  | k+1, v, i => by
    unfold maxTuple
    rcases Nat.lt_succ_iff_lt_or_eq.mp i.2 with h | h
    · have := le_maxTuple (fun i : Fin k => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ⟨i.1, h⟩
      exact le_trans this (Nat.le_max_left _ _)
    · have : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext h
      rw [this]; exact Nat.le_max_right _ _

theorem maxTuple_lt : ∀ {k : ℕ} (v : Fin k → ℕ) (B : ℕ), 0 < B → (∀ i, v i < B) → maxTuple v < B
  | 0, _, B, hB, _ => by unfold maxTuple; exact hB
  | k+1, v, B, hB, h => by
    unfold maxTuple
    exact Nat.max_lt.mpr ⟨maxTuple_lt _ B hB (fun i => h _), h _⟩

theorem exists_bound_fin : ∀ (m : ℕ) (R : Fin m → ℕ), ∃ B, ∀ j, R j ≤ B
  | 0, _ => ⟨0, fun j => j.elim0⟩
  | m+1, R => by
    obtain ⟨B, hB⟩ := exists_bound_fin m (fun j => R ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
    refine ⟨max B (R ⟨m, Nat.lt_succ_self m⟩), fun j => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp j.2 with h | h
    · exact le_trans (hB ⟨j.1, h⟩) (le_max_left _ _)
    · have : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext h
      rw [this]; exact le_max_right _ _

theorem rec_bound {k : ℕ} (base : (Fin k → ℕ) → ℕ) (step : (Fin (k+2) → ℕ) → ℕ)
    (Rb Rs : ℕ) (hb : ∀ v, base v < _root_.ack Rb (maxTuple v))
    (hs : ∀ v, step v < _root_.ack Rs (maxTuple v)) (v : Fin k → ℕ) :
    ∀ n, evalPRNatRec base step v n < _root_.ack (max Rb Rs + 1) (maxTuple v + n)
  | 0 => by
    unfold evalPRNatRec
    exact lt_of_lt_of_le (hb v) (_root_.ack_le_ack (by omega) (by omega))
  | n+1 => by
    have IH := rec_bound base step Rb Rs hb hs v n
    unfold evalPRNatRec
    refine lt_of_lt_of_le (hs _) ?_
    rw [← add_assoc, _root_.ack_succ_succ]
    refine _root_.ack_le_ack (le_max_right _ _) (le_of_lt ?_)
    apply maxTuple_lt _ _ (_root_.ack_pos _ _)
    intro i
    split_ifs with h1 h2
    · exact lt_of_le_of_lt (le_maxTuple v _)
        (lt_of_le_of_lt (Nat.le_add_right _ n) (_root_.lt_ack_right _ _))
    · exact lt_of_le_of_lt (Nat.le_add_left n _) (_root_.lt_ack_right _ _)
    · exact IH

theorem part3a : ∀ (k : Nat) (f : PRNat k), ∃ R : Nat, ∀ v : Fin k → Nat,
    evalPRNat f v < _root_.ack R (maxTuple v) := by
  intro k f
  induction f with
  | zero => exact ⟨0, fun v => by simp [evalPRNat, _root_.ack_zero]⟩
  | succ =>
    refine ⟨1, fun v => ?_⟩
    have h := le_maxTuple v ⟨0, by decide⟩
    simp only [evalPRNat, _root_.ack_one]
    omega
  | proj i =>
    refine ⟨0, fun v => ?_⟩
    have h := le_maxTuple v i
    simp only [evalPRNat, _root_.ack_zero]
    omega
  | @comp k m g hs ihg ihs =>
    obtain ⟨Rg, hg⟩ := ihg
    choose R hR using ihs
    obtain ⟨B, hB⟩ := exists_bound_fin m R
    refine ⟨max Rg B + 2, fun v => ?_⟩
    simp only [evalPRNat]
    refine lt_trans (hg _) (lt_of_le_of_lt ?_ (_root_.ack_ack_lt_ack_max_add_two Rg B (maxTuple v)))
    refine _root_.ack_mono_right _ (le_of_lt ?_)
    apply maxTuple_lt _ _ (_root_.ack_pos _ _)
    intro j
    exact lt_of_lt_of_le (hR j v) (_root_.ack_le_ack (hB j) le_rfl)
  | @prec k base step ihb ihs =>
    obtain ⟨Rb, hb⟩ := ihb
    obtain ⟨Rs, hs⟩ := ihs
    refine ⟨max (max Rb Rs + 1) 2 + 2, fun v => ?_⟩
    simp only [evalPRNat]
    refine lt_of_lt_of_le (rec_bound _ _ Rb Rs hb hs _ _) ?_
    refine le_trans ?_ (le_of_lt (_root_.ack_ack_lt_ack_max_add_two _ 2 (maxTuple v)))
    refine _root_.ack_mono_right _ ?_
    rw [_root_.ack_two]
    have h1 : maxTuple (fun i : Fin k => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ≤ maxTuple v := by
      conv_rhs => unfold maxTuple
      exact Nat.le_max_left _ _
    have h2 : v ⟨k, Nat.lt_succ_self k⟩ ≤ maxTuple v := le_maxTuple v _
    omega

theorem part3 : (∀ (k : Nat) (f : PRNat k), ∃ R : Nat, ∀ v : Fin k → Nat,
        evalPRNat f v < OMA.S_mo_194415.ack R (maxTuple v)) ∧
      ¬ ∃ f : PRNat 1, ∀ n : Nat, evalPRNat f (fun _ => n) = OMA.S_mo_194415.ack n n := by
  constructor
  · intro k f
    obtain ⟨R, hR⟩ := part3a k f
    exact ⟨R, fun v => by rw [ack_eq]; exact hR v⟩
  · rintro ⟨f, hf⟩
    obtain ⟨R, hR⟩ := part3a 1 f
    have h := hR (fun _ => R)
    rw [hf R, ack_eq] at h
    have h2 : maxTuple (fun _ : Fin 1 => R) = R := by
      simp [maxTuple]
    rw [h2] at h
    exact lt_irrefl _ h



theorem part2 : ∀ (k : Nat) (f : PRNat k), ∃ F : PRSet k,
      ∀ v : Fin k → Nat, evalPRSet F (fun i => vnOrd (v i)) = vnOrd (evalPRNat f v) := by
  intro k f
  induction f with
  | zero => exact ⟨PRSet.empty 0, fun v => by simp [evalPRSet, evalPRNat, vnOrd]⟩
  | succ =>
    refine ⟨tUnion (tPair (PRSet.proj ⟨0, by decide⟩) (tSing (PRSet.proj ⟨0, by decide⟩))), fun v => ?_⟩
    rw [ev_tUnion, ev_tPair, ev_tSing, ev_proj, union_pair_sing]
    simp [evalPRNat, vnOrd]
  | proj i => exact ⟨PRSet.proj i, fun v => by simp [evalPRSet, evalPRNat]⟩
  | @comp k m g hs ihg ihs =>
    obtain ⟨Fg, hg⟩ := ihg
    choose Fh hFh using ihs
    refine ⟨PRSet.comp Fg Fh, fun v => ?_⟩
    rw [ev_comp]
    simp only [hFh]
    rw [hg]
    simp [evalPRNat]
  | @prec k base step ihb ihs =>
    obtain ⟨Fb, hb⟩ := ihb
    obtain ⟨Fs, hs⟩ := ihs
    exact ⟨tPrec Fb Fs, ev_tPrec base step Fb Fs hb hs⟩

end OMA.W2661

open OMA.S_mo_194415 in
theorem OMA.solution : type_of% @OMA.S_mo_194415.main :=
  ⟨OMA.W2661.part1, OMA.W2661.part2, OMA.W2661.part3⟩
