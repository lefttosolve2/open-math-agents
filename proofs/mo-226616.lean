import OMAStatements.S_mo_226616
import Mathlib

namespace OMA.P226616

open OMA.S_mo_226616 Finset
open scoped RealInnerProductSpace

section gen
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem rdot_proj (n u v : V) (hn : rdot n n = 1) :
    rdot (proj n u) (proj n v) = rdot u v - rdot u n * rdot v n := by
  simp only [rdot, proj] at *
  have h1 : inner ℝ n v = inner ℝ v n := real_inner_comm _ _
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, h1, hn]
  ring

theorem proj_sub (n p q : V) : proj n p - proj n q = proj n (p - q) := by
  simp only [proj, rdot, inner_sub_left, sub_smul]
  abel

theorem sqdist_proj (n p q : V) (hn : rdot n n = 1) :
    sqdist (proj n p) (proj n q) = sqdist p q - (rdot p n - rdot q n) ^ 2 := by
  unfold sqdist
  rw [proj_sub, rdot_proj _ _ _ hn]
  simp only [rdot, inner_sub_left]
  ring

end gen

theorem along_sum {ι : Type*} (s : Finset ι) (a : Point) (g : ι → Point)
    (h : ∀ i ∈ s, along a (g i)) : along a (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    obtain ⟨t, ht⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨t', ht'⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    exact ⟨t + t', by rw [ht, ht', add_smul]⟩

theorem sum_eq_card_smul (B : Finset Point) : ∑ x ∈ B, x = (B.card : ℝ) • center B := by
  unfold center
  rcases B.eq_empty_or_nonempty with rfl | hne
  · simp
  · rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hne.card_pos.ne'), one_smul]

theorem part2 (X : Finset Point) (a : Point) (h : axis X a) : along a (∑ x ∈ X, x) := by
  obtain ⟨_, P, hcov, hfit⟩ := h
  rw [← hcov.1, Finset.sum_biUnion hcov.2.1]
  refine along_sum _ _ _ fun B hB => ?_
  obtain ⟨t, ht⟩ := (hfit B hB).1
  refine ⟨(B.card : ℝ) * t, ?_⟩
  simp only [id]
  rw [sum_eq_card_smul, ht, smul_smul]

theorem mem_of_cover {X : Finset Point} {P : Finset (Finset Point)} (hcov : cover X P)
    {B : Finset Point} (hB : B ∈ P) {x : Point} (hx : x ∈ B) : x ∈ X := by
  rw [← hcov.1]
  exact Finset.mem_biUnion.mpr ⟨B, hB, hx⟩

theorem part1 (X : Finset Point) : (∃ a, axis X a) ↔ finiteTest X := by
  constructor
  · rintro ⟨a, ha0, P, hcov, hfit⟩
    have hPmem : P ∈ X.powerset.powerset := by
      rw [Finset.mem_powerset]
      intro B hB
      rw [Finset.mem_powerset]
      intro x hx
      exact mem_of_cover hcov hB hx
    refine ⟨P, hPmem, hcov, ?_⟩
    by_cases hc : ∃ B ∈ P, center B ≠ 0
    · obtain ⟨B, hB, hcB⟩ := hc
      left
      refine ⟨B, hB, hcB, fun B' hB' => ⟨?_, fun x hx => ?_⟩⟩
      · obtain ⟨t, ht⟩ := (hfit B hB).1
        obtain ⟨t', ht'⟩ := (hfit B' hB').1
        have ht0 : t ≠ 0 := by rintro rfl; rw [zero_smul] at ht; exact hcB ht
        have haa : ⟪a, a⟫ ≠ 0 := by
          rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr ha0)
        rw [ht, ht', real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
          real_inner_smul_right, smul_smul]
        congr 1
        field_simp
      · obtain ⟨t, ht⟩ := (hfit B hB).1
        rw [ht, real_inner_smul_left, (hfit B' hB').2 x hx, mul_zero]
    · right
      push Not at hc
      refine ⟨hc, fun htop => ha0 ?_⟩
      have hsub : Submodule.span ℝ (X : Set Point) ≤ LinearMap.ker (innerₛₗ ℝ a) := by
        rw [Submodule.span_le]
        intro x hx
        rw [Finset.mem_coe, ← hcov.1, Finset.mem_biUnion] at hx
        obtain ⟨B, hB, hxB⟩ := hx
        have := (hfit B hB).2 x hxB
        rw [hc B hB, sub_zero] at this
        simpa using this
      rw [htop] at hsub
      have : a ∈ LinearMap.ker (innerₛₗ ℝ a) := hsub Submodule.mem_top
      simpa using this
  · rintro ⟨P, _, hcov, h⟩
    rcases h with ⟨B, hB, hcB, hchk⟩ | ⟨hall, hspan⟩
    · exact ⟨center B, hcB, P, hcov, fun B' hB' => ⟨⟨_, (hchk B' hB').1⟩, (hchk B' hB').2⟩⟩
    · have hne : (Submodule.span ℝ (X : Set Point))ᗮ ≠ ⊥ := by
        rw [Ne, Submodule.orthogonal_eq_bot_iff]; exact hspan
      obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      refine ⟨a, ha0, P, hcov, fun B hB => ⟨⟨0, by rw [hall B hB, zero_smul]⟩, fun x hx => ?_⟩⟩
      rw [hall B hB, sub_zero, real_inner_comm]
      exact (Submodule.mem_orthogonal _ a).mp ha x
        (Submodule.subset_span (Finset.mem_coe.mpr (mem_of_cover hcov hB hx)))

end OMA.P226616

open OMA.S_mo_226616 OMA.P226616 in
open scoped RealInnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_226616.main := by
  refine ⟨part1, part2, ?_, ?_, ?_, ?_⟩
  · intro X a b ha hb hs
    obtain ⟨t, ht⟩ := part2 X a ha
    obtain ⟨t', ht'⟩ := part2 X b hb
    have ht'0 : t' ≠ 0 := by rintro rfl; rw [zero_smul] at ht'; exact hs ht'
    refine ⟨t / t', ?_⟩
    have : t' • b = t • a := by rw [← ht, ← ht']
    calc b = t'⁻¹ • (t' • b) := by rw [smul_smul, inv_mul_cancel₀ ht'0, one_smul]
      _ = (t / t') • a := by rw [this, smul_smul, div_eq_inv_mul]
  · intro n hn p q ε hpq
    have hmean : ‖mean p - mean q‖ ≤ ε := by
      unfold mean
      rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul]
      have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have h1 : ‖∑ i, (p i - q i)‖ ≤ ∑ _i : Fin n, ε :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hpq i)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      rw [Real.norm_eq_abs, abs_inv, abs_of_pos hn']
      calc (n : ℝ)⁻¹ * ‖∑ i, (p i - q i)‖ ≤ (n : ℝ)⁻¹ * (n * ε) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ε := by field_simp
    refine ⟨hmean, fun u hu hup => ?_⟩
    have : ⟪u, mean q⟫ = -⟪u, mean p - mean q⟫ := by rw [inner_sub_right, hup]; ring
    rw [this, abs_neg]
    calc |⟪u, mean p - mean q⟫| ≤ ‖u‖ * ‖mean p - mean q‖ := abs_real_inner_le_norm _ _
      _ ≤ ε := by rw [hu, one_mul]; exact hmean
  · intro n p q r hn ⟨h1, h2⟩
    unfold equilateral
    rw [sqdist_proj n p q hn, sqdist_proj n q r hn, sqdist_proj n r p hn, h1, ← h2]
    constructor
    · rintro ⟨e1, e2⟩
      have ea : (rdot p n - rdot q n) ^ 2 = (rdot q n - rdot r n) ^ 2 := by linarith
      have eb : (rdot q n - rdot r n) ^ 2 = (rdot r n - rdot p n) ^ 2 := by
        have := h2; linarith
      set x := rdot p n - rdot q n with hx
      set y := rdot q n - rdot r n with hy
      have hz : rdot r n - rdot p n = -(x + y) := by rw [hx, hy]; ring
      rw [hz] at eb
      have hy0 : y * (2 * x + y) = 0 := by nlinarith
      have hxy : x = 0 ∧ y = 0 := by
        rcases mul_eq_zero.mp hy0 with h | h
        · refine ⟨?_, h⟩
          rw [h] at ea; exact pow_eq_zero_iff (n := 2) two_ne_zero |>.mp (by linarith)
        · have : y = -2 * x := by linarith
          rw [this] at ea
          have : x ^ 2 = 0 := by nlinarith
          have hx0 : x = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.mp this
          exact ⟨hx0, by rw [‹y = -2 * x›, hx0]; ring⟩
      constructor <;> linarith [hxy.1, hxy.2]
    · rintro ⟨e1, e2⟩
      rw [e1, e2]
      constructor <;> ring_nf
  · intro n u v hn huu huv
    rw [rdot_proj n u u hn, rdot_proj n v v hn, rdot_proj n u v hn, huu, huv]
    constructor
    · rintro ⟨e1, e2⟩
      have hsq : rdot u n ^ 2 = rdot v n ^ 2 := by nlinarith
      have hprod : rdot u n * rdot v n = 0 := by linarith
      have hu4 : rdot u n ^ 4 = 0 := by
        have : rdot u n ^ 4 = (rdot u n * rdot v n) ^ 2 := by
          rw [mul_pow, ← hsq]; ring
        rw [this, hprod]; ring
      have hu0 : rdot u n = 0 := pow_eq_zero_iff (n := 4) (by norm_num) |>.mp hu4
      refine ⟨hu0, ?_⟩
      have : rdot v n ^ 2 = 0 := by rw [← hsq, hu0]; ring
      exact pow_eq_zero_iff (n := 2) two_ne_zero |>.mp this
    · rintro ⟨e1, e2⟩
      rw [e1, e2]
      constructor <;> ring
