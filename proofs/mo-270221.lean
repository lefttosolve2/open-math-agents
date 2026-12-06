import OMAStatements.S_mo_270221
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic

open Polynomial Filter
open scoped Classical Topology
open OMA.S_mo_270221

namespace OMA.S_mo_270221.Proof

private theorem clearPower (z : ℂ) (k : ℤ) (h : 0 ≤ k ∨ z ≠ 0) :
    z ^ k * z ^ (-k).toNat = z ^ k.toNat := by
  rcases h with h | hz
  · have h₁ : (-k).toNat = 0 := by omega
    have h₂ : (k.toNat : ℤ) = k := by omega
    rw [h₁, pow_zero, mul_one, ← zpow_natCast, h₂]
  · rw [← zpow_natCast z (-k).toNat, ← zpow_add₀ hz, ← zpow_natCast z k.toNat]
    congr 1
    omega

private theorem clearNonzero (z : ℂ) (k : ℤ) (h : 0 ≤ k ∨ z ≠ 0) :
    z ^ (-k).toNat ≠ 0 := by
  rcases h with h | hz
  · have he : (-k).toNat = 0 := by omega
    simp [he]
  · exact pow_ne_zero _ hz

private theorem root_first (a b : ℕ) (x y z : ℂ) (hx : z ≠ x)
    (h : 0 ≤ exponentP a b ∨ z ≠ 0) :
    (firstPoly a b x y).IsRoot z ↔
      y = (-1 : ℂ)^a * x^a * z ^ exponentP a b / (z-x) := by
  rw [Polynomial.IsRoot, eq_div_iff (sub_ne_zero.mpr hx)]
  simp only [firstPoly, eval_sub, eval_mul, eval_C, eval_pow, eval_X, sub_eq_zero]
  rw [← clearPower z _ h, ← mul_assoc]
  exact ⟨fun he => (mul_right_cancel₀ (clearNonzero z _ h) he).symm,
    fun he => congrArg (fun t => t * z ^ (-exponentP a b).toNat) he.symm⟩

private theorem root_second (a b c : ℕ) (x z : ℂ) (h₁ : z ≠ 1)
    (h : 0 ≤ exponentQ a b c ∨ z ≠ 0) :
    (secondPoly a b c x).IsRoot z ↔
      1 = (-1 : ℂ)^((c : ℤ) - a) * x ^ ((b : ℤ) - a) *
        (x-z) * z ^ exponentQ a b c / (z-1) := by
  rw [Polynomial.IsRoot, eq_div_iff (sub_ne_zero.mpr h₁), one_mul]
  simp only [secondPoly, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one, sub_eq_zero]
  rw [← clearPower z _ h, ← mul_assoc]
  exact ⟨fun he => (mul_right_cancel₀ (clearNonzero z _ h) he).symm,
    fun he => congrArg (fun t => t * z ^ (-exponentQ a b c).toNat) he.symm⟩

private theorem forbidden_ne (a b c : ℕ) (x : ℂ) : forbidden a b c x ≠ 0 := by
  unfold forbidden
  split <;> exact mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (by simpa using X_sub_C_ne_zero (1 : ℂ))) (by simp)

private theorem allowed_iff (a b c : ℕ) (x z : ℂ) :
    ¬ (forbidden a b c x).IsRoot z ↔
      ((0 ≤ exponentP a b ∧ 0 ≤ exponentQ a b c) ∨ z ≠ 0) ∧ z ≠ x ∧ z ≠ 1 := by
  by_cases h : 0 ≤ exponentP a b ∧ 0 ≤ exponentQ a b c
  · simp [forbidden, h, Polynomial.IsRoot, mul_eq_zero, sub_eq_zero]
  · simp [forbidden, h, Polynomial.IsRoot, mul_eq_zero, sub_eq_zero]
    tauto

private theorem root_not_blocked (p d : ℂ[X]) (hd : d ≠ 0) :
    (∃ z : ℂ, p.IsRoot z ∧ ¬ d.IsRoot z) ↔ ¬ p ∣ d ^ p.natDegree := by
  classical
  constructor
  · rintro ⟨z, hz, hdz⟩ ⟨q, hq⟩
    change p.eval z = 0 at hz
    change d.eval z ≠ 0 at hdz
    have hp : (d ^ p.natDegree).eval z = 0 := by
      rw [hq, eval_mul, hz, zero_mul]
    exact (pow_ne_zero _ hdz) (by simpa using hp)
  · contrapose!
    intro h
    by_cases hp : p = 0
    · have hall : ∀ z : ℂ, d.IsRoot z := fun z => h z (by simp [hp, Polynomial.IsRoot])
      exact (hd (Polynomial.eq_zero_of_infinite_isRoot d (Set.infinite_univ.mono (by
        intro z _
        exact hall z)))).elim
    apply (IsAlgClosed.splits p).dvd_of_roots_le_roots hp
    rw [Multiset.le_iff_count]
    intro z
    by_cases hmem : z ∈ p.roots
    · have hdm : z ∈ d.roots := (mem_roots hd).2 (h z (isRoot_of_mem_roots hmem))
      rw [roots_pow, Multiset.count_nsmul]
      have hpcount := (Multiset.count_le_card z p.roots).trans (card_roots' p)
      have hdcount : 0 < Multiset.count z d.roots := Multiset.count_pos.2 hdm
      exact hpcount.trans (Nat.le_mul_of_pos_right _ hdcount)
    · simp [Multiset.count_eq_zero_of_notMem hmem]

private theorem eliminated (a b c : ℕ) (x y : ℂ) :
    Solution a b c x y ↔
      (a ≤ b ∨ x ≠ 0) ∧
      ¬commonPoly a b c x y ∣ (forbidden a b c x) ^ (commonPoly a b c x y).natDegree := by
  rw [← root_not_blocked _ _ (forbidden_ne a b c x)]
  constructor
  · rintro ⟨z, ⟨hx, hz, hzx, hz1⟩, hp, hq⟩
    refine ⟨hx, z, ?_, (allowed_iff a b c x z).2 ⟨hz, hzx, hz1⟩⟩
    rw [commonPoly, isRoot_gcd_iff_isRoot_left_right]
    exact ⟨(root_first a b x y z hzx (hz.imp And.left id)).2 hp,
      (root_second a b c x z hz1 (hz.imp And.right id)).2 hq⟩
  · rintro ⟨hx, z, hroot, hgood⟩
    obtain ⟨hz, hzx, hz1⟩ := (allowed_iff a b c x z).1 hgood
    rw [commonPoly, isRoot_gcd_iff_isRoot_left_right] at hroot
    exact ⟨z, ⟨hx, hz, hzx, hz1⟩, (root_first a b x y z hzx (hz.imp And.left id)).1 hroot.1,
      (root_second a b c x z hz1 (hz.imp And.right id)).1 hroot.2⟩

private theorem zero_family (z : ℂ) (h0 : z ≠ 0) (h1 : z ≠ 1) :
    Solution 0 0 0 (z^2) (1/(1-z)) := by
  have hsub : 1-z ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have hprod : z - z^2 ≠ 0 := by
    rw [show z - z^2 = z*(1-z) by ring]
    exact mul_ne_zero h0 hsub
  refine ⟨z, ⟨Or.inl (by omega), Or.inr h0, sub_ne_zero.mp hprod, h1⟩, ?_, ?_⟩
  · simp [exponentP]
    field_simp
  · have hz1 : z-1 ≠ 0 := sub_ne_zero.mpr h1
    simp [exponentQ]
    field_simp

private theorem missing : ¬ Solution 0 0 0 0 1 := by
  rintro ⟨z, h, _, he⟩
  have hz : z ≠ 0 := h.2.2.1
  have hz1 : z-1 ≠ 0 := sub_ne_zero.mpr h.2.2.2
  simp [exponentQ, hz] at he
  field_simp at he
  apply hz
  linear_combination he

private theorem not_closed :
    ¬∃ F : MvPolynomial (Fin 2) ℂ, ∀ x y : ℂ,
      Solution 0 0 0 x y ↔ MvPolynomial.eval ![x,y] F = 0 := by
  rintro ⟨F, hF⟩
  let f := fun z : ℂ => MvPolynomial.eval ![z^2,1/(1-z)] F
  have hf : ContinuousAt f 0 := by
    apply F.continuous_eval.continuousAt.comp
    apply continuousAt_pi.mpr
    intro i
    fin_cases i
    · exact continuousAt_id.pow 2
    · exact continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)
  have hzero : f =ᶠ[𝓝[≠] (0 : ℂ)] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin, eventually_ne_nhdsWithin (by norm_num : (0 : ℂ) ≠ 1)]
      with z h0 h1
    exact (hF _ _).mp (zero_family z h0 h1)
  have hlim : Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 0) := tendsto_const_nhds.congr' hzero.symm
  have he := tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds) hlim
  apply missing
  apply (hF 0 1).mpr
  simpa [f] using he

theorem solved : type_of% @OMA.S_mo_270221.main := ⟨eliminated, not_closed⟩

end OMA.S_mo_270221.Proof

theorem OMA.solution : type_of% @OMA.S_mo_270221.main := OMA.S_mo_270221.Proof.solved
