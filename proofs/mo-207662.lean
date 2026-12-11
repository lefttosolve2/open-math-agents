import OMAStatements.S_mo_207662
import Mathlib

open OMA.S_mo_207662
open Finset
open scoped BigOperators

namespace OMA.P_mo_207662

lemma fs {k : Nat} (f : Fin k → Int) : finIntSum k f = ∑ i, f i := by
  induction k with
  | zero => simp [finIntSum]
  | succ k ih => rw [finIntSum, ih, Fin.sum_univ_castSucc]; rfl

lemma dot {k : Nat} (b : DPClass k) :
    dpDot b b = b.n ^ 2 - ∑ i, b.m i ^ 2 := by
  simp [dpDot, fs, pow_two]

lemma deg {k : Nat} (b : DPClass k) : acDeg b = 3 * b.n + ∑ i, b.m i := by
  simp [acDeg, dpDot, antiCan, fs, Finset.sum_neg_distrib]

lemma anti (k : Nat) : dpDot (antiCan k) (antiCan k) = 9 - (k : Int) := by
  simp [dot, antiCan]

lemma adeg {k : Nat} (a b : DPClass k) : acDeg (dpAdd a b) = acDeg a + acDeg b := by
  simp [deg, dpAdd, Finset.sum_add_distrib]; ring

lemma indeg {k : Nat} (E : DPClass k → Prop) (b : DPClass k)
    (h : ∀ c, E c → 1 ≤ acDeg c) (hb : E b) (hd : acDeg b = 1) :
    IsIndecomposable E b := by
  refine ⟨hb, ?_⟩
  intro a c ha hc he
  have h' := congrArg acDeg he
  rw [adeg, hd] at h'
  linarith [h a ha, h c hc]

lemma parity {k : Nat} (b : DPClass k) : 2 ∣ (dpDot b b - acDeg b) := by
  have hn : 2 ∣ b.n * (b.n - 1) := even_iff_two_dvd.mp (Int.even_mul_pred_self _)
  have hm : 2 ∣ ∑ i : Fin k, b.m i * (b.m i + 1) :=
    Finset.dvd_sum fun i _ => even_iff_two_dvd.mp (Int.even_mul_succ_self _)
  rw [dot, deg]
  have he : (b.n ^ 2 - ∑ i, b.m i ^ 2) - (3 * b.n + ∑ i, b.m i) =
      b.n * (b.n - 1) - 2 * b.n - ∑ i, b.m i * (b.m i + 1) := by
    simp [mul_add, Finset.sum_add_distrib, pow_two]; ring
  rw [he]
  exact dvd_sub (dvd_sub hn (dvd_mul_right 2 _)) hm

lemma cs {k : Nat} (b : DPClass k) :
    (∑ i, b.m i) ^ 2 ≤ (k : Int) * ∑ i, b.m i ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
    (fun _ => (1 : Int)) b.m

lemma hodge {k : Nat} (hk : k ≤ 8) (b : DPClass k) :
    (9 - (k : Int)) * dpDot b b ≤ acDeg b * acDeg b := by
  have hc := cs b
  by_cases hz : k = 0
  · subst k
    simp [dot, deg]
    ring_nf
    rfl
  have hmul := mul_nonneg (show 0 ≤ (9 : Int) - k by omega) (sub_nonneg.mpr hc)
  have hs := sq_nonneg ((k : Int) * b.n + 3 * (∑ i, b.m i))
  rw [dot, deg]
  have he : 0 ≤ (k : Int) * ((3 * b.n + ∑ i, b.m i) * (3 * b.n + ∑ i, b.m i) -
      (9 - (k : Int)) * (b.n ^ 2 - ∑ i, b.m i ^ 2)) := by
    nlinarith only [hmul, hs]
  have hh := (mul_nonneg_iff_of_pos_left (show 0 < (k : Int) by omega)).mp he
  linarith

lemma eqclass {k : Nat} {a b : DPClass k} (hn : a.n = b.n)
    (hm : ∀ i, a.m i = b.m i) : a = b := by
  cases a
  cases b
  simp only [DPClass.mk.injEq]
  exact ⟨hn, funext hm⟩

lemma zprod (z : Int) : 0 ≤ z * (z + 1) := by
  by_cases h : 0 ≤ z
  · exact mul_nonneg h (by omega)
  · nlinarith [mul_nonneg (show 0 ≤ -z by omega) (show 0 ≤ -z - 1 by omega)]

lemma uniq8 (b : DPClass 8) (hd : acDeg b = 1) (hb : 0 ≤ dpDot b b) :
    b = antiCan 8 := by
  have hh := hodge (by decide : 8 ≤ 8) b
  have hp := parity b
  rw [hd] at hh hp
  norm_num at hh
  have hq : dpDot b b = 1 := by omega
  rw [dot] at hq
  rw [deg] at hd
  have hc := cs b
  norm_num at hc
  have hq' : (∑ i, b.m i ^ 2) = b.n ^ 2 - 1 := by linarith
  have hs' : (∑ i, b.m i) = 1 - 3 * b.n := by omega
  rw [hq', hs'] at hc
  have hn : b.n = 3 := by
    have hs : (b.n - 3) ^ 2 ≤ 0 := by nlinarith only [hc]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hs (sq_nonneg _)))
  apply eqclass hn
  have hz : ∑ i : Fin 8, (b.m i + 1) ^ 2 = 0 := by
    simp [add_sq, Finset.sum_add_distrib, ← Finset.mul_sum, hq', hs', hn]
  intro i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (b.m j + 1))).mp hz i (mem_univ i)
  change b.m i = -1
  have := sq_eq_zero_iff.mp hi
  omega

lemma p1 : Part1 := by
  refine ⟨anti, fun k b => parity b, fun k E b => indeg E b, fun k hk b => hodge hk b, ?_, ?_⟩
  · intro k hk b hd hb
    have hh := hodge (show k ≤ 8 by omega) b
    rw [hd] at hh
    have hp := parity b
    rw [hd] at hp
    have hi : 2 ≤ 9 - (k : Int) := by omega
    have hlt : dpDot b b < 1 := by
      by_contra! h
      nlinarith [mul_nonneg (show 0 ≤ 9 - (k : Int) - 2 by omega)
        (show 0 ≤ dpDot b b - 1 by omega)]
    exact ⟨by omega, hd⟩
  · intro b hd hb
    by_cases h : dpDot b b = -1
    · exact Or.inl ⟨h, hd⟩
    · exact Or.inr (uniq8 b hd (by omega))

def subC {k : Nat} (b a : DPClass k) : DPClass k :=
  ⟨b.n - a.n, fun i => b.m i - a.m i⟩

lemma adds {k : Nat} (b a : DPClass k) : dpAdd a (subC b a) = b := by
  apply eqclass <;> simp [dpAdd, subC]

lemma eff1 (b : DPClass 1) : Eff1 b ↔
    0 ≤ b.n ∧ 0 ≤ b.n + b.m 0 ∧ 1 ≤ 2 * b.n + b.m 0 := by
  unfold Eff1
  have hz : b = dpZero 1 ↔ b.n = 0 ∧ b.m 0 = 0 := by
    constructor
    · rintro rfl; simp [dpZero]
    · rintro ⟨hn, hm⟩
      apply eqclass hn
      intro i; fin_cases i; exact hm
  change (¬ b = dpZero 1) ∧ 0 ≤ b.n ∧ 0 ≤ b.n + b.m 0 ↔ _
  rw [hz]; omega

lemma eff2 (b : DPClass 2) : Eff2 b ↔
    0 ≤ b.n ∧ 0 ≤ b.n + b.m 0 ∧ 0 ≤ b.n + b.m 1 ∧
      1 ≤ 3 * b.n + b.m 0 + b.m 1 := by
  unfold Eff2
  constructor
  · rintro ⟨a,c,d,h,hn,h0,h1⟩
    change b.m 0 = _ at h0
    change b.m 1 = _ at h1
    omega
  · rintro ⟨hn,h0,h1,hs⟩
    refine ⟨(b.n + b.m 0).toNat, (b.n + b.m 1).toNat, b.n.toNat, ?_, ?_, ?_, ?_⟩
    all_goals first | change b.m 0 = _ | change b.m 1 = _ | skip
    all_goals omega

lemma weight {k : Nat} (E : DPClass k → Prop) (w : DPClass k → Int)
    (h : ∀ b, E b → 1 ≤ w b) (ha : ∀ b c, w (dpAdd b c) = w b + w c)
    (b : DPClass k) (he : E b) (hw : w b = 1) : IsIndecomposable E b := by
  refine ⟨he, ?_⟩
  intro a c h1 h2 h'
  have hh := congrArg w h'
  rw [ha, hw] at hh
  linarith [h a h1, h c h2]

lemma p2 : Part2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b
    constructor
    · rintro ⟨hb, hi⟩
      change 1 ≤ b.n at hb
      by_cases h : b.n = 1
      · exact eqclass h (fun i => Fin.elim0 i)
      · exact False.elim (hi (dpLine 0) (subC b (dpLine 0)) (by simp [Eff0, dpLine]) (by simp [Eff0, subC, dpLine]; omega) (adds _ _))
    · rintro rfl
      apply weight Eff0 DPClass.n <;> simp [Eff0, dpAdd, dpLine]
  · intro b
    constructor
    · rintro ⟨hb, hi⟩
      rw [eff1] at hb
      by_cases hw : 2 * b.n + b.m 0 = 1
      · by_cases hn : b.n = 0
        · left; apply eqclass hn; intro i; fin_cases i; simp [dpExcep]; omega
        · right; apply eqclass (by change b.n = 1; omega)
          intro i; fin_cases i; change b.m 0 = -1; omega
      · by_cases hn : 0 < b.n
        · exact False.elim (hi dpSubExcep1 (subC b dpSubExcep1)
            (by norm_num [eff1, dpSubExcep1]) (by simp [eff1, subC, dpSubExcep1]; omega) (adds _ _))
        · exact False.elim (hi (dpExcep 0) (subC b (dpExcep 0))
            (by norm_num [eff1, dpExcep]) (by simp [eff1, subC, dpExcep]; omega) (adds _ _))
    · rintro (rfl | rfl) <;>
        apply weight Eff1 (fun b => 2 * b.n + b.m 0) <;>
        simp [eff1, dpAdd, dpExcep, dpSubExcep1] <;> (try omega)
  · rintro ⟨_, h⟩
    apply h (dpExcep 0) dpSubExcep1 <;> try norm_num [eff1, dpExcep, dpSubExcep1]
    apply eqclass (by rfl); intro i; fin_cases i; decide
  · intro b
    constructor
    · rintro ⟨hb, hi⟩
      rw [eff2] at hb
      by_cases hw : 3 * b.n + b.m 0 + b.m 1 = 1
      · by_cases hn : b.n = 1
        · right; right; apply eqclass hn
          intro i; fin_cases i <;> norm_num [dpLine2] <;> omega
        · by_cases h0 : b.m 0 = 1
          · left; apply eqclass (by change b.n = 0; omega)
            intro i; fin_cases i <;> norm_num [dpExcep] <;> omega
          · right; left; apply eqclass (by change b.n = 0; omega)
            intro i; fin_cases i <;> norm_num [dpExcep] <;> omega
      · by_cases hn : 0 < b.n
        · exact False.elim (hi dpLine2 (subC b dpLine2) (by norm_num [eff2, dpLine2])
            (by simp [eff2, subC, dpLine2]; omega) (adds _ _))
        · by_cases h0 : 0 < b.m 0
          · exact False.elim (hi (dpExcep 0) (subC b (dpExcep 0)) (by norm_num [eff2, dpExcep])
              (by norm_num [eff2, subC, dpExcep]; omega) (adds _ _))
          · exact False.elim (hi (dpExcep 1) (subC b (dpExcep 1)) (by norm_num [eff2, dpExcep])
              (by norm_num [eff2, subC, dpExcep]; omega) (adds _ _))
    · rintro (rfl | rfl | rfl) <;>
        apply weight Eff2 (fun b => 3 * b.n + b.m 0 + b.m 1) <;>
        norm_num [eff2, dpAdd, dpExcep, dpLine2] <;> omega
  · rintro ⟨_, h⟩
    apply h (dpExcep 0) (subC (dpLine 2) (dpExcep 0))
    · norm_num [eff2, dpExcep]
    · norm_num [eff2, subC, dpExcep, dpLine]
    · exact adds _ _

lemma exdata {k : Nat} (b : DPClass k) (h : IsExceptional b) :
    (∑ i, b.m i ^ 2) = b.n ^ 2 + 1 ∧ (∑ i, b.m i) = 1 - 3 * b.n := by
  obtain ⟨h1,h2⟩ := h
  rw [dot] at h1; rw [deg] at h2
  exact ⟨by linarith, by linarith⟩

lemma p3 : Part3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b h
    obtain ⟨h1,h2⟩ := exdata b h
    simp at h1
    nlinarith [sq_nonneg b.n]
  · intro k hk b h
    obtain ⟨hq,hs⟩ := exdata b h
    have hh := cs b
    rw [hq, hs] at hh
    have hp : (9 - (k : Int)) * b.n * b.n - 6 * b.n + (1 - (k : Int)) ≤ 0 := by nlinarith only [hh]
    have hn : 0 ≤ b.n := by
      have hlow : -1 ≤ b.n := by
        by_contra! hn
        nlinarith only [hp, mul_nonneg (show 0 ≤ (8 : Int) - k by omega) (show 0 ≤ b.n ^ 2 + 1 by positivity),
          mul_nonneg (show 0 ≤ -b.n - 2 by omega) (show 0 ≤ -b.n + 8 by omega)]
      have hsum : 0 ≤ ∑ i, b.m i * (b.m i - 1) := sum_nonneg fun i _ => by
        nlinarith only [zprod (-b.m i)]
      simp only [mul_sub, mul_one, ← pow_two, sum_sub_distrib, hq, hs] at hsum
      by_contra! hn
      have hh' : b.n = -1 := by omega
      norm_num [hh'] at hsum
    refine ⟨hp, hn, ?_⟩
    have hu : b.n ≤ 7 := by
      by_contra! hn
      nlinarith only [hp, mul_nonneg (show 0 ≤ (8 : Int) - k by omega) (show 0 ≤ b.n ^ 2 + 1 by positivity),
        mul_nonneg (show 0 ≤ b.n - 8 by omega) (show 0 ≤ b.n + 2 by omega)]
    have he : b.n ≠ 7 := by
      intro he
      have hsum : 0 ≤ ∑ i, (b.m i + 2) * (b.m i + 3) := sum_nonneg fun i _ => by
        nlinarith only [zprod (b.m i + 2)]
      have hr : (∑ i, (b.m i + 2) * (b.m i + 3)) =
          (∑ i, b.m i ^ 2) + 5 * (∑ i, b.m i) + 6 * (k : Int) := by
        simp only [add_mul, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, pow_two]
        norm_num; ring
      rw [hr, hq, hs, he] at hsum
      norm_num at hsum
      omega
    have hu' : b.n ≤ 6 := by omega
    interval_cases k <;> interval_cases hn' : b.n <;> (try norm_num [maxExcepDeg, hn'] at hp ⊢) <;> omega
  · intro k b h hn
    obtain ⟨hq,hs⟩ := exdata b h
    rw [hn] at hq hs
    norm_num at hq hs
    have hz : ∑ i, b.m i * (b.m i - 1) = 0 := by
      simp [mul_sub, ← pow_two, sum_sub_distrib, hq, hs]
    have hval (i : Fin k) : b.m i = 0 ∨ b.m i = 1 := by
      have hi := (sum_eq_zero_iff_of_nonneg (fun j _ => by
        nlinarith only [zprod (-b.m j)])).mp hz i (mem_univ i)
      rcases mul_eq_zero.mp hi with h | h <;> omega
    have hex : ∃ i, b.m i = 1 := by
      by_contra! h
      have hh (i : Fin k) : b.m i = 0 := (hval i).resolve_right (h i)
      simp [hh] at hs
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, eqclass hn ?_⟩
    intro j
    by_cases hj : j = i
    · simp [dpExcep, hj, hi]
    · have hr := sum_erase_add (s := univ) b.m (mem_univ i)
      rw [hs, hi] at hr
      have hzero : ∑ j ∈ univ.erase i, b.m j = 0 := by omega
      have hj0 := (sum_eq_zero_iff_of_nonneg (fun x _ => by rcases hval x with h | h <;> omega)).mp hzero j (by simp [hj])
      simp [dpExcep, hj, hj0]
  · intro k b h hn
    obtain ⟨hq,hs⟩ := exdata b h
    rw [hn] at hq hs
    norm_num at hq hs
    refine ⟨?_, by simpa [fs] using hs⟩
    have hz : ∑ i, b.m i * (b.m i + 1) = 0 := by
      simp [mul_add, ← pow_two, sum_add_distrib, hq, hs]
    intro i
    rcases mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun j _ => zprod (b.m j))).mp hz i (mem_univ i)) with h | h <;> omega
  · intro k b h hn
    obtain ⟨hq,hs⟩ := exdata b h
    rw [hn] at hq hs
    norm_num at hq hs
    refine ⟨?_, by simpa [fs] using hs⟩
    have hz : ∑ i, b.m i * (b.m i + 1) = 0 := by
      simp [mul_add, ← pow_two, sum_add_distrib, hq, hs]
    intro i
    rcases mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun j _ => zprod (b.m j))).mp hz i (mem_univ i)) with h | h <;> omega

def ln {k : Nat} (i j : Fin k) : DPClass k := ⟨1, fun x => if x = i ∨ x = j then -1 else 0⟩
def con7 : DPClass 7 := ⟨2, fun x => if x.val < 5 then -1 else 0⟩

lemma p4 : Part4 := by
  refine ⟨?_, ?_, ?_, ?_, uniq8⟩
  · refine ⟨[ln 0 1, ln 0 2, ln 1 2, dpExcep 0, dpExcep 1, dpExcep 2], rfl, ?_, ?_⟩
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> unfold IsExceptional <;> decide +kernel
    · apply eqclass (by decide +kernel)
      intro i; fin_cases i <;> decide +kernel
  · refine ⟨[ln 0 1, ln 2 3, ln 4 5], rfl, ?_, ?_⟩
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> unfold IsExceptional <;> decide +kernel
    · apply eqclass (by decide +kernel)
      intro i; fin_cases i <;> decide +kernel
  · refine ⟨[con7, ln 5 6], rfl, ?_, ?_⟩
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> unfold IsExceptional <;> decide +kernel
    · apply eqclass (by decide +kernel)
      intro i; fin_cases i <;> decide +kernel
  · intro E h he
    exact indeg E _ h he (by decide +kernel)

end OMA.P_mo_207662

theorem OMA.solution : type_of% @OMA.S_mo_207662.main := by
  exact ⟨OMA.P_mo_207662.p1, OMA.P_mo_207662.p2, OMA.P_mo_207662.p3, OMA.P_mo_207662.p4⟩
