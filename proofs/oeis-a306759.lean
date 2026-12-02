import OMAStatements.S_oeis_a306759
import Mathlib

namespace OMA.S_oeis_a306759
namespace Sol

lemma rep_succ (b k : ℕ) : repunit b (k+1) = 1 + b * repunit b k := by
  unfold repunit
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  try simp [pow_succ, mul_comm]

lemma ofDigits_rep (b d k : ℕ) : Nat.ofDigits b (List.replicate k d) = d * repunit b k := by
  induction k with
  | zero => simp [repunit]
  | succ k ih => rw [List.replicate_succ, Nat.ofDigits_cons, ih, rep_succ]; ring

lemma rep_ge (b m : ℕ) (hm : 1 ≤ m) : b ^ (m-1) ≤ repunit b m := by
  unfold repunit
  exact Finset.single_le_sum (f := fun i => b ^ i) (fun i _ => Nat.zero_le _)
    (Finset.mem_range.mpr (by omega))

lemma brazil_rep {n b : ℕ} (hp : n.Prime) (h : IsBrazilianInBase n b) :
    ∃ j, n = repunit b (j+3) := by
  obtain ⟨hb, hbn, hall⟩ := h
  have hn0 : n ≠ 0 := hp.ne_zero
  have hne : Nat.digits b n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn0
  obtain ⟨d, t, ht⟩ := List.exists_cons_of_ne_nil hne
  have hdm : d ∈ Nat.digits b n := by rw [ht]; simp
  have hrep : Nat.digits b n = List.replicate (Nat.digits b n).length d := by
    rw [List.eq_replicate_iff]
    exact ⟨rfl, fun x hx => hall x hx d hdm⟩
  have hdb : d < b := Nat.digits_lt_base hb hdm
  have hn : n = d * repunit b (Nat.digits b n).length := by
    have := Nat.ofDigits_digits b n
    rw [← ofDigits_rep, ← hrep]; exact this.symm
  generalize (Nat.digits b n).length = k at hn
  match k, hn with
  | 0, hn => simp [repunit] at hn; try exact absurd hn hn0
  | 1, hn => simp [repunit] at hn; try omega
  | 2, hn =>
    have : repunit b 2 = 1 + b := by simp [repunit, Finset.sum_range_succ]; try ring
    rw [this] at hn
    rcases Nat.prime_mul_iff.mp (hn ▸ hp) with ⟨_, h1⟩ | ⟨_, h1⟩
    · omega
    · subst h1; omega
  | j+3, hn =>
    refine ⟨j, ?_⟩
    have hR : 1 < repunit b (j+3) := by
      have e : repunit b (j+3) = 1 + b * repunit b (j+2) := rep_succ b (j+2)
      have h3 := rep_ge b (j+2) (by omega)
      have h4 : 1 ≤ b ^ (j+2-1) := Nat.one_le_pow _ _ (by omega)
      have h5 : 1 ≤ repunit b (j+2) := le_trans h4 h3
      have h6 : b * 1 ≤ b * repunit b (j+2) := Nat.mul_le_mul_left _ h5
      omega
    rcases Nat.prime_mul_iff.mp (hn ▸ hp) with ⟨_, h1⟩ | ⟨_, h1⟩
    · omega
    · subst h1; simpa using hn

lemma rep_inj (b : ℕ) : True := trivial

lemma summableF : Summable (fun x : ℕ × ℕ => (1 : ℝ) / (repunit (x.1+2) (x.2+3) : ℕ)) := by
  have h1 : Summable (fun b : ℕ => (1:ℝ) / ((b+1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  have h2 : Summable (fun m : ℕ => ((1:ℝ)/2) ^ m) := summable_geometric_two
  have h3 := Summable.mul_of_nonneg h1 h2 (fun _ => by positivity) (fun _ => by positivity)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun x => ?_) h3
  obtain ⟨b, m⟩ := x
  simp only
  have hge := rep_ge (b+2) (m+3) (by omega)
  have h4 : (b+2)^2 * 2^m ≤ repunit (b+2) (m+3) := by
    refine le_trans ?_ hge
    show _ ≤ (b+2)^(m+3-1)
    have : m+3-1 = 2 + m := by omega
    rw [this, pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have h5 : (((b+2)^2 * 2^m : ℕ) : ℝ) ≤ (repunit (b+2) (m+3) : ℕ) := by exact_mod_cast h4
  push_cast at h5
  have h6 : (0:ℝ) < ((b:ℝ)+2)^2 * 2^m := by positivity
  calc (1:ℝ) / (repunit (b+2) (m+3) : ℕ) ≤ 1 / (((b:ℝ)+2)^2 * 2^m) :=
        one_div_le_one_div_of_le h6 h5
    _ ≤ 1 / ((b+1 : ℕ) : ℝ) ^ 2 * (1/2)^m := by
        rw [one_div_pow, ← one_div_mul_one_div]
        push_cast
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply one_div_le_one_div_of_le (by positivity)
        have hb0 : (0:ℝ) ≤ b := Nat.cast_nonneg b
        nlinarith

lemma summable_f : Summable reciprocalTerm := by
  classical
  let S : Set ℕ := {p | IsBrazilianPrime p}
  have hf : reciprocalTerm = S.indicator (fun p : ℕ => (1:ℝ) / p) := by
    funext p
    by_cases h : IsBrazilianPrime p
    · simp [reciprocalTerm, S, h]
    · simp [reciprocalTerm, S, h]
  rw [hf, ← summable_subtype_iff_indicator]
  have hex : ∀ p : S, ∃ x : ℕ × ℕ, (p : ℕ) = repunit (x.1+2) (x.2+3) := by
    rintro ⟨p, hp, b, m, hb, hm, he⟩
    exact ⟨(b-2, m-3), by simp only; rw [he]; congr 1 <;> omega⟩
  choose g hg using hex
  have hinj : Function.Injective g := by
    intro p q h
    apply Subtype.ext
    rw [hg p, hg q, h]
  have := summableF.comp_injective hinj
  refine this.congr (fun p => ?_)
  simp only [Function.comp, ← hg p]
  

lemma class31 : IsTwiceBrazilian 31 := by
  refine ⟨5, 2, by norm_num, ⟨by norm_num, by norm_num, ?_⟩, ⟨by norm_num, by norm_num, ?_⟩⟩
  · have h : Nat.digits 5 31 = [1,1,1] := by norm_num
    rw [h]; simp
  · have h : Nat.digits 2 31 = [1,1,1,1,1] := by norm_num
    rw [h]; simp

lemma class8191 : IsTwiceBrazilian 8191 := by
  refine ⟨90, 2, by norm_num, ⟨by norm_num, by norm_num, ?_⟩, ⟨by norm_num, by norm_num, ?_⟩⟩
  · have h : Nat.digits 90 8191 = [1,1,1] := by norm_num
    rw [h]; simp
  · have h : Nat.digits 2 8191 = [1,1,1,1,1,1,1,1,1,1,1,1,1] := by norm_num
    rw [h]; simp

lemma bp31 : IsBrazilianPrime 31 := ⟨by norm_num, 5, 3, by norm_num, by norm_num, by decide⟩
lemma bp8191 : IsBrazilianPrime 8191 := ⟨by norm_num, 90, 3, by norm_num, by norm_num, by decide⟩

lemma classify (G : GoormaghtighConjecture) (p : ℕ) :
    (p.Prime ∧ IsTwiceBrazilian p) ↔ p = 31 ∨ p = 8191 := by
  constructor
  · rintro ⟨hp, b, c, hbc, hb, hc⟩
    obtain ⟨j, hj⟩ := brazil_rep hp hb
    obtain ⟨k, hk⟩ := brazil_rep hp hc
    have h1 := hb.1
    have h2 := hc.1
    have key : ∀ x y m n : ℕ, 1 < y → y < x → 2 < m → 2 < n → p = repunit x m →
        p = repunit y n → p = 31 ∨ p = 8191 := by
      intro x y m n hy hyx hm hn e1 e2
      rcases G x y m n hy hyx hm hn (e1.symm.trans e2) with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · left; rw [e1]; decide
      · right; rw [e1]; decide
    rcases lt_or_gt_of_ne hbc with h | h
    · exact key c b (k+3) (j+3) h1 h (by omega) (by omega) hk hj
    · exact key b c (j+3) (k+3) h2 h (by omega) (by omega) hj hk
  · rintro (rfl | rfl)
    · exact ⟨by norm_num, class31⟩
    · exact ⟨by norm_num, class8191⟩

end Sol
end OMA.S_oeis_a306759
open OMA.S_oeis_a306759 OMA.S_oeis_a306759.Sol

theorem OMA.solution : type_of% @OMA.S_oeis_a306759.main := by
  classical
  refine ⟨fun G => ⟨classify G, by norm_num [List.replicate], by norm_num [List.replicate], by norm_num [List.replicate], by norm_num [List.replicate]⟩, ?_⟩
  have hs := summable_f
  unfold brazilianPrimeConstant
  rw [hs.tsum_eq_add_tsum_ite 31]
  have hs2 : Summable (fun n => if n = 31 then 0 else reciprocalTerm n) := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
    · split_ifs <;> simp [reciprocalTerm] <;> split_ifs <;> positivity
    · split_ifs <;> simp [reciprocalTerm] <;> split_ifs <;> simp
  rw [hs2.tsum_eq_add_tsum_ite 8191]
  have a : reciprocalTerm 31 = 1/31 := by simp [reciprocalTerm, bp31]
  have b : reciprocalTerm 8191 = 1/8191 := by simp [reciprocalTerm, bp8191]
  have c : (fun n => if n = 8191 then (0:ℝ) else (if n = 31 then 0 else reciprocalTerm n))
      = fun n => if n = 31 ∨ n = 8191 then 0 else reciprocalTerm n := by
    funext n; by_cases h1 : n = 31 <;> by_cases h2 : n = 8191 <;> simp [h1, h2]
  rw [c, a]
  simp only [if_neg (by norm_num : ¬ (8191 = 31))]
  rw [b]; ring

