-- Upstream: statements/mo-207662.lean (declaration OMA.S_mo_207662.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_207662
import Mathlib

open OMA.S_mo_207662

namespace SB207662

lemma fs : ∀ (k : Nat) (f : Fin k → Int), finIntSum k f = ∑ i, f i
  | 0, f => by simp [finIntSum]
  | k + 1, f => by rw [finIntSum, fs k, Fin.sum_univ_castSucc]; rfl

lemma dp_ext {k : Nat} {β γ : DPClass k} (h1 : β.n = γ.n) (h2 : ∀ i, β.m i = γ.m i) : β = γ := by
  cases β; cases γ; simp only [DPClass.mk.injEq]; exact ⟨h1, funext h2⟩

lemma sd {k : Nat} (β : DPClass k) : dpDot β β = β.n ^ 2 - ∑ i, β.m i ^ 2 := by
  unfold dpDot; rw [fs]; simp [sq]

lemma ac_eq {k : Nat} (β : DPClass k) : acDeg β = 3 * β.n + ∑ i, β.m i := by
  unfold acDeg dpDot antiCan; rw [fs]; simp

lemma ac_add {k : Nat} (a b : DPClass k) : acDeg (dpAdd a b) = acDeg a + acDeg b := by
  simp only [ac_eq, dpAdd, Finset.sum_add_distrib]; ring

lemma cs (k : Nat) (m : Fin k → Int) : (∑ i, m i) ^ 2 ≤ k * ∑ i, m i ^ 2 := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : Int)) m
  simpa using this

lemma lin (k : Nat) (m : Fin k → Int) (c : Int) :
    ∑ i, (m i - c) * (m i - c - 1) = ∑ i, m i ^ 2 - (2 * c + 1) * ∑ i, m i + c * (c + 1) * k := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  have : c * (c + 1) * (k : Int) = ∑ _i : Fin k, c * (c + 1) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [this, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma cnn (x : Int) : 0 ≤ x * (x - 1) := by
  rcases le_or_gt x 0 with h | h <;> nlinarith

lemma cb (k : Nat) (m : Fin k → Int) (c : Int) :
    0 ≤ ∑ i, m i ^ 2 - (2 * c + 1) * ∑ i, m i + c * (c + 1) * k := by
  rw [← lin]; exact Finset.sum_nonneg fun i _ => cnn _

lemma two_vals (k : Nat) (m : Fin k → Int) (c : Int)
    (h : ∑ i, m i ^ 2 - (2 * c + 1) * ∑ i, m i + c * (c + 1) * k = 0) :
    ∀ i, m i = c ∨ m i = c + 1 := by
  intro i
  rw [← lin] at h
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => cnn (m j - c))).1 h i (Finset.mem_univ _)
  rcases mul_eq_zero.1 this with h | h
  · left; linarith
  · right; linarith

lemma par {k : Nat} (β : DPClass k) : 2 ∣ (dpDot β β - acDeg β) := by
  rw [sd, ac_eq]
  have h1 : (2 : Int) ∣ ∑ i, (β.m i ^ 2 + β.m i) := Finset.dvd_sum fun i _ => by
    have := even_iff_two_dvd.mp (Int.even_mul_succ_self (β.m i))
    have e : β.m i ^ 2 + β.m i = β.m i * (β.m i + 1) := by ring
    rw [e]; exact this
  have h2 : (2 : Int) ∣ β.n ^ 2 - 3 * β.n := by
    have := even_iff_two_dvd.mp (Int.even_mul_succ_self β.n)
    have e : β.n ^ 2 - 3 * β.n = β.n * (β.n + 1) - 2 * (2 * β.n) := by ring
    rw [e]; exact dvd_sub this (dvd_mul_right _ _)
  have e : β.n ^ 2 - ∑ i, β.m i ^ 2 - (3 * β.n + ∑ i, β.m i) =
      (β.n ^ 2 - 3 * β.n) - ∑ i, (β.m i ^ 2 + β.m i) := by
    rw [Finset.sum_add_distrib]; ring
  rw [e]; exact dvd_sub h2 h1

lemma hodge {k : Nat} (hk8 : k ≤ 8) (β : DPClass k) :
    (9 - (k : Int)) * dpDot β β ≤ acDeg β * acDeg β := by
  rw [sd, ac_eq]
  have h1 := cs k β.m
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp <;> nlinarith
  · have hk' : (0 : Int) < k := by exact_mod_cast hk
    have hk8' : (k : Int) ≤ 8 := by exact_mod_cast hk8
    have key : 0 ≤ (k : Int) * ((3 * β.n + ∑ i, β.m i) * (3 * β.n + ∑ i, β.m i) -
        (9 - (k : Int)) * (β.n ^ 2 - ∑ i, β.m i ^ 2)) := by
      nlinarith [sq_nonneg ((k : Int) * β.n + 3 * ∑ i, β.m i),
        mul_nonneg (by linarith : (0 : Int) ≤ 9 - k)
          (by linarith : (0 : Int) ≤ k * ∑ i, β.m i ^ 2 - (∑ i, β.m i) ^ 2)]
    have := (mul_nonneg_iff_of_pos_left hk').1 key
    linarith

lemma eqcase (β : DPClass 8) (hac : acDeg β = 1) (hd : dpDot β β = 1) : β = antiCan 8 := by
  rw [sd] at hd; rw [ac_eq] at hac
  have h1 := cs 8 β.m
  push_cast at h1
  have h8 : (8 * β.n + 3 * ∑ i, β.m i) ^ 2 ≤ 0 := by nlinarith
  have h8' : 8 * β.n + 3 * ∑ i, β.m i = 0 := by nlinarith [sq_nonneg (8 * β.n + 3 * ∑ i, β.m i)]
  have hn : β.n = 3 := by omega
  have hS : ∑ i, β.m i = -8 := by omega
  have hQ : ∑ i, β.m i ^ 2 = 8 := by rw [hn] at hd; linarith
  have hz : ∑ i, (β.m i + 1) ^ 2 = 0 := by
    have : ∀ i, (β.m i + 1) ^ 2 = β.m i ^ 2 + 2 * β.m i + 1 := fun i => by ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hS, hQ]
    simp
  have hm := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (β.m i + 1))).1 hz
  refine dp_ext (by simp [antiCan, hn]) (fun i => ?_)
  have := hm i (Finset.mem_univ _)
  have : β.m i + 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  simp [antiCan]; linarith

lemma arith (k : Nat) (hk : k ≤ 8) (n S Q : Int) (hQ : Q = n ^ 2 + 1) (hS : S = 1 - 3 * n)
    (hcs : S ^ 2 ≤ k * Q) (h0 : 0 ≤ Q - (2 * 0 + 1) * S + 0 * (0 + 1) * k)
    (h3 : 0 ≤ Q - (2 * (-3) + 1) * S + (-3) * (-3 + 1) * k) :
    (9 - (k : Int)) * n * n - 6 * n + (1 - (k : Int)) ≤ 0 ∧ 0 ≤ n ∧ n ≤ (maxExcepDeg k : Int) := by
  subst hQ hS
  interval_cases k <;> simp only [maxExcepDeg] <;> push_cast at * <;>
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

lemma exc {k : Nat} (β : DPClass k) (h : IsExceptional β) :
    ∑ i, β.m i ^ 2 = β.n ^ 2 + 1 ∧ ∑ i, β.m i = 1 - 3 * β.n := by
  obtain ⟨h1, h2⟩ := h
  rw [sd] at h1; rw [ac_eq] at h2
  exact ⟨by linarith, by linarith⟩

lemma z1 (β : DPClass 1) : β = dpZero 1 ↔ β.n = 0 ∧ β.m ⟨0, Nat.zero_lt_one⟩ = 0 :=
  ⟨fun h => by subst h; simp [dpZero], fun ⟨h1, h2⟩ => dp_ext h1 (fun i => by
    fin_cases i; exact h2)⟩

lemma eff1 (β : DPClass 1) : Eff1 β ↔ ¬ (β.n = 0 ∧ β.m ⟨0, Nat.zero_lt_one⟩ = 0) ∧ 0 ≤ β.n ∧
    0 ≤ β.n + β.m ⟨0, Nat.zero_lt_one⟩ := by
  unfold Eff1; rw [Ne, z1]

lemma e1 {β γ : DPClass 1} (h1 : β.n = γ.n)
    (h2 : β.m ⟨0, Nat.zero_lt_one⟩ = γ.m ⟨0, Nat.zero_lt_one⟩) : β = γ :=
  dp_ext h1 (fun i => by fin_cases i; exact h2)

lemma eff2 (β : DPClass 2) : Eff2 β ↔ 0 ≤ β.n ∧ 0 ≤ β.m ⟨0, by omega⟩ + β.n ∧
    0 ≤ β.m ⟨1, by omega⟩ + β.n ∧ 1 ≤ 3 * β.n + β.m ⟨0, by omega⟩ + β.m ⟨1, by omega⟩ := by
  unfold Eff2; constructor
  · rintro ⟨a, b, c, h, hn, h0, h1⟩; omega
  · rintro ⟨h1, h2, h3, h4⟩
    have t1 := Int.toNat_of_nonneg h1
    have t2 := Int.toNat_of_nonneg h2
    have t3 := Int.toNat_of_nonneg h3
    refine ⟨(β.m ⟨0, by omega⟩ + β.n).toNat, (β.m ⟨1, by omega⟩ + β.n).toNat, β.n.toNat,
      ?_, ?_, ?_, ?_⟩ <;> omega

lemma e2 {β γ : DPClass 2} (h1 : β.n = γ.n) (h2 : β.m ⟨0, by omega⟩ = γ.m ⟨0, by omega⟩)
    (h3 : β.m ⟨1, by omega⟩ = γ.m ⟨1, by omega⟩) : β = γ :=
  dp_ext h1 (fun i => by fin_cases i; exact h2; exact h3)

lemma onehot (k : Nat) (m : Fin k → Int) (h01 : ∀ i, m i = 0 ∨ m i = 0 + 1) (hs : ∑ i, m i = 1) :
    ∃ i, ∀ j, m j = if j = i then 1 else 0 := by
  have hn : ∀ j, 0 ≤ m j := fun j => by rcases h01 j with h | h <;> omega
  obtain ⟨i, hi⟩ : ∃ i, m i = 1 := by
    by_contra hc; push_neg at hc
    have : ∑ j, m j = 0 := Finset.sum_eq_zero fun j _ => by
      rcases h01 j with h | h
      · exact h
      · exact absurd (by omega) (hc j)
    omega
  refine ⟨i, fun j => ?_⟩
  split_ifs with hji
  · subst hji; exact hi
  · have hle : ∑ l ∈ ({i, j} : Finset (Fin k)), m l ≤ ∑ l, m l :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun l _ _ => hn l)
    rw [Finset.sum_pair (Ne.symm hji)] at hle
    have := hn j; omega

end SB207662

open SB207662 in
theorem OMA.solution : type_of% @OMA.S_mo_207662.main := by
  have p1c : ∀ (k : Nat) (Eff : DPClass k → Prop) (β : DPClass k),
      (∀ γ, Eff γ → 1 ≤ acDeg γ) → Eff β → acDeg β = 1 → IsIndecomposable Eff β := by
    intro k Eff β hE hb ha
    refine ⟨hb, fun b1 b2 h1 h2 he => ?_⟩
    have := ac_add b1 b2; rw [he] at this
    have := hE b1 h1; have := hE b2 h2; omega
  have p1f : ∀ β : DPClass 8, acDeg β = 1 → -1 ≤ dpDot β β → IsExceptional β ∨ β = antiCan 8 := by
    intro β ha hd
    have h := hodge (le_refl 8) β
    have hp := par β
    rw [ha] at h hp; push_cast at h
    have : dpDot β β = -1 ∨ dpDot β β = 1 := by omega
    rcases this with h1 | h1
    · exact Or.inl ⟨h1, ha⟩
    · exact Or.inr (eqcase β ha h1)
  show Part1 ∧ Part2 ∧ Part3 ∧ Part4
  unfold Part1 Part2 Part3 Part4
  refine ⟨⟨fun k => ?_, fun k β => par β, p1c, fun k hk β => hodge hk β, fun k hk β ha hd => ?_,
    p1f⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  -- Part 1
  · unfold dpDot antiCan; rw [fs]; simp
  · have h := hodge (by omega) β
    have hp := par β
    rw [ha] at h hp
    have hk' : (k : Int) ≤ 7 := by exact_mod_cast hk
    have : dpDot β β ≤ 0 := by
      by_contra hc; push_neg at hc; nlinarith
    exact ⟨by omega, ha⟩
  -- Part 2
  · intro β; constructor
    · rintro ⟨hE, hind⟩; unfold Eff0 at hE
      have h1 : β.n = 1 := by
        by_contra hne
        apply hind (dpLine 0) ⟨β.n - 1, β.m⟩ (by simp [Eff0, dpLine]) (by show 1 ≤ β.n - 1; omega)
        exact dp_ext (by show 1 + (β.n - 1) = β.n; ring) (fun i => i.elim0)
      exact dp_ext (by simpa [dpLine] using h1) (fun i => i.elim0)
    · rintro rfl
      refine ⟨by simp [Eff0, dpLine], fun b1 b2 h1 h2 he => ?_⟩
      have := congrArg DPClass.n he; simp [dpAdd, dpLine] at this; unfold Eff0 at h1 h2; omega
  · intro β; constructor
    · rintro ⟨hE, hind⟩; rw [eff1] at hE
      have ht : 2 * β.n + β.m ⟨0, Nat.zero_lt_one⟩ ≤ 1 := by
        by_contra hc; push_neg at hc
        by_cases ha : 1 ≤ β.n + β.m ⟨0, Nat.zero_lt_one⟩
        · apply hind (dpExcep ⟨0, Nat.zero_lt_one⟩) ⟨β.n, fun _ => β.m ⟨0, Nat.zero_lt_one⟩ - 1⟩
          · rw [eff1]; simp [dpExcep]
          · rw [eff1]; simp only; omega
          · exact e1 (by simp [dpAdd, dpExcep]) (by simp [dpAdd, dpExcep])
        · apply hind dpSubExcep1 ⟨β.n - 1, fun _ => β.m ⟨0, Nat.zero_lt_one⟩ + 1⟩
          · rw [eff1]; simp [dpSubExcep1]
          · rw [eff1]; simp only; omega
          · exact e1 (by simp [dpAdd, dpSubExcep1]) (by simp [dpAdd, dpSubExcep1])
      have : (β.n = 0 ∧ β.m ⟨0, Nat.zero_lt_one⟩ = 1) ∨
          (β.n = 1 ∧ β.m ⟨0, Nat.zero_lt_one⟩ = -1) := by omega
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact e1 (by simpa [dpExcep] using h1) (by simpa [dpExcep] using h2)
      · right; exact e1 (by simpa [dpSubExcep1] using h1) (by simpa [dpSubExcep1] using h2)
    · rintro (rfl | rfl)
      · refine ⟨by rw [eff1]; simp [dpExcep], fun b1 b2 h1 h2 he => ?_⟩
        rw [eff1] at h1 h2
        have hn := congrArg DPClass.n he
        have hm := congrArg (fun b : DPClass 1 => b.m ⟨0, Nat.zero_lt_one⟩) he
        simp [dpAdd, dpExcep] at hn hm h1 h2; omega
      · refine ⟨by rw [eff1]; simp [dpSubExcep1], fun b1 b2 h1 h2 he => ?_⟩
        rw [eff1] at h1 h2
        have hn := congrArg DPClass.n he
        have hm := congrArg (fun b : DPClass 1 => b.m ⟨0, Nat.zero_lt_one⟩) he
        simp [dpAdd, dpSubExcep1] at hn hm h1 h2; omega
  · rintro ⟨-, hind⟩
    exact hind (dpExcep ⟨0, Nat.zero_lt_one⟩) dpSubExcep1 (by rw [eff1]; simp [dpExcep])
      (by rw [eff1]; simp [dpSubExcep1])
      (e1 (by simp [dpAdd, dpExcep, dpSubExcep1, dpLine]) (by simp [dpAdd, dpExcep, dpSubExcep1, dpLine]))
  · intro β; constructor
    · rintro ⟨hE, hind⟩; rw [eff2] at hE
      have ht : 3 * β.n + β.m ⟨0, by omega⟩ + β.m ⟨1, by omega⟩ ≤ 1 := by
        by_contra hc; push_neg at hc
        by_cases ha : 1 ≤ β.m ⟨0, by omega⟩ + β.n
        · apply hind (dpExcep ⟨0, by omega⟩) ⟨β.n, fun j => if j = ⟨0, by omega⟩ then β.m ⟨0, by omega⟩ - 1 else β.m ⟨1, by omega⟩⟩
          · rw [eff2]; simp [dpExcep]
          · rw [eff2]; simp at *; omega
          · exact e2 (by simp [dpAdd, dpExcep]) (by simp [dpAdd, dpExcep]) (by simp [dpAdd, dpExcep])
        · by_cases hb : 1 ≤ β.m ⟨1, by omega⟩ + β.n
          · apply hind (dpExcep ⟨1, by omega⟩) ⟨β.n, fun j => if j = ⟨0, by omega⟩ then β.m ⟨0, by omega⟩ else β.m ⟨1, by omega⟩ - 1⟩
            · rw [eff2]; simp [dpExcep]
            · rw [eff2]; simp at *; omega
            · exact e2 (by simp [dpAdd, dpExcep]) (by simp [dpAdd, dpExcep]) (by simp [dpAdd, dpExcep])
          · apply hind dpLine2 ⟨β.n - 1, fun j => β.m j + 1⟩
            · rw [eff2]; simp [dpLine2]
            · rw [eff2]; simp only; omega
            · exact e2 (by simp [dpAdd, dpLine2]) (by simp [dpAdd, dpLine2]) (by simp [dpAdd, dpLine2])
      have : (β.n = 0 ∧ β.m ⟨0, by omega⟩ = 1 ∧ β.m ⟨1, by omega⟩ = 0) ∨
          (β.n = 0 ∧ β.m ⟨0, by omega⟩ = 0 ∧ β.m ⟨1, by omega⟩ = 1) ∨
          (β.n = 1 ∧ β.m ⟨0, by omega⟩ = -1 ∧ β.m ⟨1, by omega⟩ = -1) := by omega
      rcases this with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · left; exact e2 (by simpa [dpExcep] using h1) (by simpa [dpExcep] using h2) (by simpa [dpExcep] using h3)
      · right; left; exact e2 (by simpa [dpExcep] using h1) (by simpa [dpExcep] using h2) (by simpa [dpExcep] using h3)
      · right; right; exact e2 (by simpa [dpLine2] using h1) (by simpa [dpLine2] using h2) (by simpa [dpLine2] using h3)
    · intro hβ
      have hE : Eff2 β := by
        rw [eff2]; rcases hβ with rfl | rfl | rfl <;> simp [dpExcep, dpLine2]
      refine ⟨hE, fun b1 b2 h1 h2 he => ?_⟩
      rw [eff2] at h1 h2
      have hn := congrArg DPClass.n he
      have hm0 := congrArg (fun b : DPClass 2 => b.m ⟨0, by omega⟩) he
      have hm1 := congrArg (fun b : DPClass 2 => b.m ⟨1, by omega⟩) he
      simp only [dpAdd] at hn hm0 hm1
      rcases hβ with rfl | rfl | rfl <;> simp [dpExcep, dpLine2] at hn hm0 hm1 h1 h2 <;> omega
  · rintro ⟨-, hind⟩
    apply hind (dpExcep ⟨0, by omega⟩) ⟨1, fun j => if j = ⟨0, by omega⟩ then -1 else 0⟩
    · rw [eff2]; simp [dpExcep]
    · rw [eff2]; simp
    · exact e2 (by simp [dpAdd, dpExcep, dpLine]) (by simp [dpAdd, dpExcep, dpLine]) (by simp [dpAdd, dpExcep, dpLine])
  -- Part 3
  · intro β h
    obtain ⟨h1, _⟩ := exc β h
    simp at h1; nlinarith [sq_nonneg β.n]
  · intro k hk β h
    obtain ⟨hQ, hS⟩ := exc β h
    obtain ⟨a, b, c⟩ := arith k hk β.n _ _ hQ hS (cs k β.m) (cb k β.m 0) (cb k β.m (-3))
    exact ⟨a, b, c⟩
  · intro k β h hn
    obtain ⟨hQ, hS⟩ := exc β h
    rw [hn] at hQ hS
    have h01 := two_vals k β.m 0 (by rw [hQ, hS]; ring)
    obtain ⟨i, hi⟩ := onehot k β.m h01 (by rw [hS]; ring)
    exact ⟨i, dp_ext (by simp [dpExcep, hn]) (fun j => by rw [hi j]; simp [dpExcep])⟩
  · intro k β h hn
    obtain ⟨hQ, hS⟩ := exc β h
    rw [hn] at hQ hS
    have h01 := two_vals k β.m (-1) (by rw [hQ, hS]; ring)
    refine ⟨fun i => ?_, by rw [fs, hS]; ring⟩
    rcases h01 i with h | h
    · right; exact h
    · left; linarith
  · intro k β h hn
    obtain ⟨hQ, hS⟩ := exc β h
    rw [hn] at hQ hS
    have h01 := two_vals k β.m (-1) (by rw [hQ, hS]; ring)
    refine ⟨fun i => ?_, by rw [fs, hS]; ring⟩
    rcases h01 i with h | h
    · right; exact h
    · left; linarith
  -- Part 4
  · refine ⟨[dpExcep 0, dpExcep 1, dpExcep 2, ⟨1, ![-1, -1, 0]⟩, ⟨1, ![-1, 0, -1]⟩, ⟨1, ![0, -1, -1]⟩],
      rfl, fun c hc => by simp at hc; rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold IsExceptional; decide), dp_ext (by decide) (fun i => by fin_cases i <;> decide)⟩
  · refine ⟨[⟨2, ![-1, -1, -1, -1, -1, 0]⟩, ⟨1, ![0, 0, 0, 0, -1, -1]⟩, dpExcep 4],
      rfl, fun c hc => by simp at hc; rcases hc with rfl | rfl | rfl <;> (unfold IsExceptional; decide), dp_ext (by decide) (fun i => by fin_cases i <;> decide)⟩
  · refine ⟨[⟨2, ![-1, -1, -1, -1, -1, 0, 0]⟩, ⟨1, ![0, 0, 0, 0, 0, -1, -1]⟩],
      rfl, fun c hc => by simp at hc; rcases hc with rfl | rfl <;> (unfold IsExceptional; decide), dp_ext (by decide) (fun i => by fin_cases i <;> decide)⟩
  · intro Eff hE hA
    exact p1c 8 Eff _ hE hA (by decide)
  · intro β ha hd
    rcases p1f β ha (by omega) with h | h
    · exact absurd h.1 (by omega)
    · exact h
