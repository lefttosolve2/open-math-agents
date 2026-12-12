import OMAStatements.S_oeis_a006370

/-!
# Positive cycles and the size of the escaping set

Every nonrepeating orbit has a tail starting at an odd number coprime to three.
Each such number q has two distinct odd predecessors of the same kind at most
22q under the accelerated odd map. Their successor is unique, so generation k
has at least 2^k distinct elements at most 22^k q. If q has a nonrepeating
orbit, all these predecessors do too. Comparing powers yields at least X^(1/5)
such starts up to every sufficiently large X. Together with the cycle
hypothesis this gives the stated reduction.

For stronger analytic bounds on the total number of predecessors, see
I. Krasikov and J. C. Lagarias, Bounds for the 3x+1 problem using difference
inequalities, Acta Arithmetica 109 (2003), 237–258, Theorem 6.1. The elementary
bound used here is proved in the file.
-/

namespace OMA.R_oeis_a006370_R3

open OMA.S_oeis_a006370

/-- Every positive periodic orbit visits one. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → (∃ k : ℕ, 0 < k ∧ collatzStep^[k] n = n) → ReachesOne n

/-- For arbitrarily large cutoffs, fewer than the fifth root of the cutoff
odd starting values coprime to three have a trajectory with no repeated value. -/
def H2 : Prop :=
  ∀ L : ℕ, ∃ X ≥ L,
    ({n : ℕ | n ≤ X ∧ n % 2 = 1 ∧ n % 3 ≠ 0 ∧
      Function.Injective (fun i : ℕ => collatzStep^[i] n)} : Set ℕ).ncard ^ 5 < X

lemma orbit_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < collatzStep^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    generalize hx : collatzStep^[k] n = x at ih ⊢
    unfold collatzStep
    split
    · rename_i he
      have := Nat.even_iff.mp he
      omega
    · omega

lemma reaches_odd {n : ℕ} (hn : 0 < n) :
    ∃ k : ℕ, collatzStep^[k] n % 2 = 1 ∧
      (n % 3 ≠ 0 → collatzStep^[k] n % 3 ≠ 0) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : Even n
    · have hmod := Nat.even_iff.mp he
      have hstep : collatzStep n = n / 2 := by simp [collatzStep, he]
      obtain ⟨k, hk, hthree⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply, hstep]
      exact ⟨hk, fun h => hthree (by omega)⟩
    · refine ⟨0, ?_, fun h => h⟩
      simp only [Function.iterate_zero_apply]
      rw [Nat.even_iff] at he
      omega

lemma injective_of_hits {a q : ℕ} (h : ∃ k : ℕ, collatzStep^[k] a = q)
    (hi : Function.Injective (fun i : ℕ => collatzStep^[i] q)) :
    Function.Injective (fun i : ℕ => collatzStep^[i] a) := by
  obtain ⟨k, rfl⟩ := h
  intro i j hij
  apply hi
  change collatzStep^[i] (collatzStep^[k] a) = collatzStep^[j] (collatzStep^[k] a)
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm i k,
    add_comm j k, Function.iterate_add_apply, Function.iterate_add_apply]
  exact congrArg (collatzStep^[k]) hij

lemma reaches_of_repeat (hc : H1) {n i j : ℕ} (hn : 0 < n) (hij : i < j)
    (hr : collatzStep^[i] n = collatzStep^[j] n) : ReachesOne n := by
  have hper : collatzStep^[j - i] (collatzStep^[i] n) = collatzStep^[i] n := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le, ← hr]
  obtain ⟨k, hk⟩ := hc _ (orbit_pos hn i) ⟨j - i, by omega, hper⟩
  exact ⟨k + i, by rwa [Function.iterate_add_apply]⟩

lemma counterexample_seed (hc : H1) {n : ℕ} (hn : 0 < n) (h : ¬ ReachesOne n) :
    ∃ q : ℕ, 0 < q ∧ q % 2 = 1 ∧ q % 3 ≠ 0 ∧
      Function.Injective (fun i : ℕ => collatzStep^[i] q) := by
  obtain ⟨k, hk, _⟩ := reaches_odd hn
  have hodd : ¬ Even (collatzStep^[k] n) := by rw [Nat.even_iff]; omega
  have hstep : collatzStep^[k + 1] n = 3 * collatzStep^[k] n + 1 := by
    simp [Function.iterate_succ_apply', collatzStep, hodd]
  obtain ⟨l, hl, h3⟩ := reaches_odd (orbit_pos hn (k + 1))
  let s := l + (k + 1)
  have hs : collatzStep^[s] n = collatzStep^[l] (collatzStep^[k + 1] n) :=
    Function.iterate_add_apply ..
  refine ⟨collatzStep^[s] n, orbit_pos hn s, hs ▸ hl, hs ▸ h3 (by rw [hstep]; omega), ?_⟩
  intro i j hij
  change collatzStep^[i] (collatzStep^[s] n) = collatzStep^[j] (collatzStep^[s] n) at hij
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at hij
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact (h (reaches_of_repeat hc hn (Nat.add_lt_add_right hlt s) hij)).elim
  · exact heq
  · exact (h (reaches_of_repeat hc hn (Nat.add_lt_add_right hgt s) hij.symm)).elim

/-- For an odd unit modulo three, two of the first three integral odd predecessors
    are units again. They have the form (2^e * q - 1) / 3 with e at most six. -/
lemma parents (q : ℕ) (hq : 0 < q) (ho : q % 2 = 1) (hu : q % 3 ≠ 0) :
    ∃ a b : ℕ, a ≠ b ∧
      (0 < a ∧ a % 2 = 1 ∧ a % 3 ≠ 0 ∧ a ≤ 22 * q ∧ ∃ e : ℕ, 3 * a + 1 = 2 ^ e * q) ∧
      (0 < b ∧ b % 2 = 1 ∧ b % 3 ≠ 0 ∧ b ≤ 22 * q ∧ ∃ e : ℕ, 3 * b + 1 = 2 ^ e * q) := by
  let k := q / 18
  have cases_q : q = 18*k+1 ∨ q = 18*k+5 ∨ q = 18*k+7 ∨
      q = 18*k+11 ∨ q = 18*k+13 ∨ q = 18*k+17 := by dsimp [k]; omega
  rcases cases_q with h | h | h | h | h | h
  · refine ⟨24*k+1, 96*k+5, ?_, ⟨?_, ?_, ?_, ?_, 2, ?_⟩, ⟨?_, ?_, ?_, ?_, 4, ?_⟩⟩ <;> omega
  · refine ⟨48*k+13, 192*k+53, ?_, ⟨?_, ?_, ?_, ?_, 3, ?_⟩, ⟨?_, ?_, ?_, ?_, 5, ?_⟩⟩ <;> omega
  · refine ⟨96*k+37, 384*k+149, ?_, ⟨?_, ?_, ?_, ?_, 4, ?_⟩, ⟨?_, ?_, ?_, ?_, 6, ?_⟩⟩ <;> omega
  · refine ⟨12*k+7, 48*k+29, ?_, ⟨?_, ?_, ?_, ?_, 1, ?_⟩, ⟨?_, ?_, ?_, ?_, 3, ?_⟩⟩ <;> omega
  · refine ⟨24*k+17, 384*k+277, ?_, ⟨?_, ?_, ?_, ?_, 2, ?_⟩, ⟨?_, ?_, ?_, ?_, 6, ?_⟩⟩ <;> omega
  · refine ⟨12*k+11, 192*k+181, ?_, ⟨?_, ?_, ?_, ?_, 1, ?_⟩, ⟨?_, ?_, ?_, ?_, 5, ?_⟩⟩ <;> omega

lemma odd_target_unique {a q r e f : ℕ} (hq : q % 2 = 1) (hr : r % 2 = 1)
    (h : 3 * a + 1 = 2 ^ e * q) (h' : 3 * a + 1 = 2 ^ f * r) : q = r := by
  have hn : 3 * a + 1 ≠ 0 := by omega
  have x := Nat.maxPowDvdDiv_of_pow_mul_eq hn h.symm (by omega : ¬2 ∣ q)
  have y := Nat.maxPowDvdDiv_of_pow_mul_eq hn h'.symm (by omega : ¬2 ∣ r)
  exact congrArg Prod.snd (x.symm.trans y)

lemma halve_pow (q e : ℕ) : collatzStep^[e] (2 ^ e * q) = q := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_succ_apply, pow_succ', Nat.mul_assoc]
    have he : Even (2 * (2 ^ e * q)) := even_two_mul _
    simpa [collatzStep, he] using ih

lemma reaches_parent {a q e : ℕ} (ha : a % 2 = 1)
    (h : 3 * a + 1 = 2 ^ e * q) : collatzStep^[e + 1] a = q := by
  have ho : ¬ Even a := by rw [Nat.even_iff]; omega
  rw [Function.iterate_succ_apply, show collatzStep a = 3 * a + 1 by simp [collatzStep, ho],
    h, halve_pow]

lemma tree_count (G : ℕ → Prop) (R : ℕ → ℕ → Prop)
    (unique : ∀ {x u v}, R x u → R x v → u = v)
    (branch : ∀ u, G u → ∃ a b, a ≠ b ∧ G a ∧ G b ∧
      a ≤ 22 * u ∧ b ≤ 22 * u ∧ R a u ∧ R b u)
    {q : ℕ} (hq : G q) (k : ℕ) :
    ∃ s : Finset ℕ, 2 ^ k ≤ s.card ∧ ∀ x ∈ s, G x ∧ x ≤ 22 ^ k * q := by
  classical
  have available (u : ℕ) : ∃ p : Finset ℕ, G u →
      p.card = 2 ∧ ∀ x ∈ p, G x ∧ x ≤ 22 * u ∧ R x u := by
    by_cases hu : G u
    · obtain ⟨a, b, hab, ha, hb, hau, hbu, hra, hrb⟩ := branch u hu
      refine ⟨{a, b}, fun _ => ⟨Finset.card_pair_eq_two_iff.mpr hab, ?_⟩⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨ha, hau, hra⟩
      · obtain rfl := Finset.mem_singleton.mp hx
        exact ⟨hb, hbu, hrb⟩
    · exact ⟨∅, fun h => (hu h).elim⟩
  choose p hp using available
  induction k with
  | zero =>
    exact ⟨{q}, by simp, by simpa using hq⟩
  | succ k ih =>
    obtain ⟨s, hs, hgood⟩ := ih
    have hd : (s : Set ℕ).PairwiseDisjoint p := by
      intro u hu v hv huv
      refine Finset.disjoint_left.mpr fun x hxu hxv => huv (unique (x := x) ?_ ?_)
      · exact ((hp u (hgood u hu).1).2 x hxu).2.2
      · exact ((hp v (hgood v hv).1).2 x hxv).2.2
    refine ⟨s.biUnion p, ?_, ?_⟩
    · rw [Finset.card_biUnion hd]
      calc
        2 ^ (k + 1) ≤ s.card * 2 := by rw [pow_succ]; omega
        _ = ∑ _u ∈ s, 2 := by simp
        _ = ∑ u ∈ s, (p u).card :=
          Finset.sum_congr rfl fun u hu => ((hp u (hgood u hu).1).1).symm
    · intro x hx
      obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hug, huq⟩ := hgood u hu
      obtain ⟨hxg, hxb, _⟩ := (hp u hug).2 x hxu
      refine ⟨hxg, hxb.trans ?_⟩
      calc
        22 * u ≤ 22 * (22 ^ k * q) := Nat.mul_le_mul_left _ huq
        _ = 22 ^ (k + 1) * q := by ring

lemma scale_amplification (k : ℕ) : 22 ^ k * (k + 3) ≤ 3 * 32 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    calc
      22 ^ (k + 1) * (k + 1 + 3)
          = 22 ^ k * (22 * (k + 1 + 3)) := by rw [pow_succ]; ring
      _ ≤ 22 ^ k * (32 * (k + 3)) := Nat.mul_le_mul_left _ (by omega)
      _ = (22 ^ k * (k + 3)) * 32 := by ring
      _ ≤ (3 * 32 ^ k) * 32 := Nat.mul_le_mul_right 32 ih
      _ = 3 * 32 ^ (k + 1) := by rw [pow_succ]; ring

lemma inverse_scale {q : ℕ} (hq : 0 < q) :
    ∃ L : ℕ, ∀ X ≥ L, ∃ k : ℕ, 22 ^ k * q ≤ X ∧ X ≤ (2 ^ k) ^ 5 := by
  refine ⟨22 ^ (66 * q) * q, ?_⟩
  intro X hX
  have hdiv : 22 ^ (66 * q) ≤ X / q := (Nat.le_div_iff_mul_le hq).mpr hX
  let k := Nat.log 22 (X / q)
  have hk : 66 * q ≤ k := Nat.le_log_of_pow_le (by decide) hdiv
  have hpos : 0 < X / q := lt_of_lt_of_le (by positivity) hdiv
  refine ⟨k, (Nat.le_div_iff_mul_le hq).mp (Nat.pow_log_le_self 22 hpos.ne'), ?_⟩
  have hup : X < 22 ^ (k+1) * q :=
    (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 22) (X / q))
  have ha := scale_amplification k
  have hb := Nat.mul_le_mul_left (22 ^ k) (show 3 * (22 * q) ≤ k+3 by omega)
  have hc : 22 ^ (k+1) * q ≤ 32 ^ k := by
    rw [pow_succ]
    nlinarith only [ha, hb]
  exact hup.le.trans (hc.trans_eq (by rw [← pow_mul, Nat.mul_comm k 5, pow_mul]; rfl))

lemma many_injective_starts {q : ℕ} (hq : 0 < q) (ho : q % 2 = 1) (hu : q % 3 ≠ 0)
    (hi : Function.Injective (fun i : ℕ => collatzStep^[i] q)) :
    ∃ L : ℕ, ∀ X ≥ L,
      X ≤ ({n : ℕ | n ≤ X ∧ n % 2 = 1 ∧ n % 3 ≠ 0 ∧
        Function.Injective (fun i : ℕ => collatzStep^[i] n)} : Set ℕ).ncard ^ 5 := by
  let G := fun n : ℕ => 0 < n ∧ n % 2 = 1 ∧ n % 3 ≠ 0 ∧
    Function.Injective (fun i : ℕ => collatzStep^[i] n)
  let R := fun a u : ℕ => u % 2 = 1 ∧ ∃ e : ℕ, 3 * a + 1 = 2 ^ e * u
  have unique : ∀ {x u v}, R x u → R x v → u = v := by
    rintro x u v ⟨hu', e, he⟩ ⟨hv', f, hf⟩
    exact odd_target_unique hu' hv' he hf
  have branch : ∀ u, G u → ∃ a b, a ≠ b ∧ G a ∧ G b ∧
      a ≤ 22 * u ∧ b ≤ 22 * u ∧ R a u ∧ R b u := by
    rintro u ⟨up, uo, u3, ui⟩
    obtain ⟨a, b, hab, ⟨ap, ao, a3, abnd, e, he⟩, ⟨bp, bo, b3, bbnd, f, hf⟩⟩ :=
      parents u up uo u3
    exact ⟨a, b, hab, ⟨ap, ao, a3, injective_of_hits ⟨e + 1, reaches_parent ao he⟩ ui⟩,
      ⟨bp, bo, b3, injective_of_hits ⟨f + 1, reaches_parent bo hf⟩ ui⟩, abnd, bbnd,
      ⟨uo, e, he⟩, ⟨uo, f, hf⟩⟩
  obtain ⟨L, scale⟩ := inverse_scale hq
  refine ⟨L, ?_⟩
  intro X hX
  obtain ⟨k, hcut, hsize⟩ := scale X hX
  obtain ⟨s, hs, hmem⟩ := tree_count G R unique branch (show G q from ⟨hq, ho, hu, hi⟩) k
  let E : Set ℕ := {n | n ≤ X ∧ n % 2 = 1 ∧ n % 3 ≠ 0 ∧
    Function.Injective (fun i : ℕ => collatzStep^[i] n)}
  have hsub : (s : Set ℕ) ⊆ E := by
    intro n hn
    obtain ⟨⟨_, hodd, hunit, hinj⟩, hbound⟩ := hmem n hn
    exact ⟨hbound.trans hcut, hodd, hunit, hinj⟩
  have hfin : E.Finite := (Set.finite_Iic X).subset (fun _ hn => hn.1)
  have hcard : s.card ≤ E.ncard := by
    simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub hfin
  exact hsize.trans (Nat.pow_le_pow_left (hs.trans hcard) 5)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a006370.main := by
  intro hc hs n hn
  by_contra h
  obtain ⟨q, hq, ho, hu, hi⟩ := counterexample_seed hc hn h
  obtain ⟨L, hlarge⟩ := many_injective_starts hq ho hu hi
  obtain ⟨X, hX, hsmall⟩ := hs L
  exact (Nat.not_lt_of_ge (hlarge X hX)) hsmall

end OMA.R_oeis_a006370_R3
