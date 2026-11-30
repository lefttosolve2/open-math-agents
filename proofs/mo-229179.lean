import OMAStatements.S_mo_229179
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.SMul

namespace MO229179Proof

open OMA.S_mo_229179

private lemma mul_mem_jacobsonRadical {R : Type} [Ring R] {s x : R}
    (hx : x ∈ jacobsonRadical R) : s * x ∈ jacobsonRadical R := by
  intro r
  rw [← mul_assoc]
  exact hx (r * s)

private lemma exists_step_of_mem_smulSubmodule {R : Type} [Ring R]
    {M : Type} [AddCommGroup M] [Module R M] {m : M}
    (hm : m ∈ smulSubmodule (jacobsonRadical R) M) :
    ∀ p : R, p • m ≠ 0 → ∃ a ∈ jacobsonRadical R, ∃ y : M, (p * a) • y ≠ 0 := by
  refine Submodule.span_induction (p := fun m _ => ∀ p : R, p • m ≠ 0 →
      ∃ a ∈ jacobsonRadical R, ∃ y : M, (p * a) • y ≠ 0) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨a, ha, y, rfl⟩ p hp
    exact ⟨a, ha, y, by rwa [mul_smul]⟩
  · intro p hp; exact absurd (smul_zero p) hp
  · intro x y _ _ ihx ihy p hp
    rw [smul_add] at hp
    by_cases hx : p • x = 0
    · rw [hx, zero_add] at hp
      exact ihy p hp
    · exact ihx p hx
  · intro s x _ ihx p hp
    rw [← mul_smul] at hp
    rcases ihx (p * s) hp with ⟨a, ha, y, hay⟩
    exact ⟨s * a, mul_mem_jacobsonRadical ha, y, by rwa [← mul_assoc]⟩

/-- Any element of the submodule spanned by `{e_k - a_k • e_{k+1}}` in `ℕ →₀ R` is a finite
left-linear combination `∑ k ∈ Finset.range m, c k • (e_k - a_k • e_{k+1})`. -/
private lemma mem_rel_span_iff_exists_sum {R : Type} [Ring R] (a : ℕ → R)
    {v : ℕ →₀ R}
    (hv : v ∈ Submodule.span R
      (Set.range fun k : ℕ => Finsupp.single k (1 : R) - a k • Finsupp.single (k + 1) (1 : R))) :
    ∃ (m : ℕ) (c : ℕ → R),
      v = ∑ k ∈ Finset.range m,
        c k • (Finsupp.single k (1 : R) - a k • Finsupp.single (k + 1) (1 : R)) := by
  refine Submodule.span_induction (p := fun v _ => ∃ (m : ℕ) (c : ℕ → R),
      v = ∑ k ∈ Finset.range m,
        c k • (Finsupp.single k (1 : R) - a k • Finsupp.single (k + 1) (1 : R))) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨k, rfl⟩
    refine ⟨k + 1, fun i => if i = k then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [hik]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hnot
  · exact ⟨0, fun _ => 0, by simp⟩
  · rintro x y _ _ ⟨m₁, c₁, rfl⟩ ⟨m₂, c₂, rfl⟩
    let m := max m₁ m₂
    let c₁' : ℕ → R := fun i => if i < m₁ then c₁ i else 0
    let c₂' : ℕ → R := fun i => if i < m₂ then c₂ i else 0
    refine ⟨m, fun i => c₁' i + c₂' i, ?_⟩
    have h1 : ∑ k ∈ Finset.range m₁,
        c₁ k • (Finsupp.single k (1 : R) - a k • Finsupp.single (k + 1) (1 : R)) =
      ∑ k ∈ Finset.range m,
        c₁' k • (Finsupp.single k (1 : R) - a k • Finsupp.single (k + 1) (1 : R)) := by
      rw [← Finset.sum_subset (Finset.range_mono (le_max_left m₁ m₂))]
      · apply Finset.sum_congr rfl
        intro k hk
        simp [c₁', Finset.mem_range.mp hk]
      · intro k _ hk
        simp [c₁', Finset.mem_range.not.mp hk]
    have h2 : ∑ k ∈ Finset.range m₂,
        c₂ k • (Finsupp.single k (1 : R) - a k • Finsupp.single (k + 1) (1 : R)) =
      ∑ k ∈ Finset.range m,
        c₂' k • (Finsupp.single k (1 : R) - a k • Finsupp.single (k + 1) (1 : R)) := by
      rw [← Finset.sum_subset (Finset.range_mono (le_max_right m₁ m₂))]
      · apply Finset.sum_congr rfl
        intro k hk
        simp [c₂', Finset.mem_range.mp hk]
      · intro k _ hk
        simp [c₂', Finset.mem_range.not.mp hk]
    rw [h1, h2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [add_smul]
  · rintro r x _ ⟨m, c, rfl⟩
    refine ⟨m, fun k => r * c k, ?_⟩
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_smul]

/-- Evaluating the Bass relation sum at index `j`. -/
private lemma eval_rel_sum {R : Type} [Ring R] (a c : ℕ → R) (m j : ℕ) :
    (∑ k ∈ Finset.range m,
      c k • (Finsupp.single k (1 : R) - a k • Finsupp.single (k + 1) (1 : R))) j =
      (if j < m then c j else 0) - (if 0 < j ∧ j - 1 < m then c (j - 1) * a (j - 1) else 0) := by
  rw [Finsupp.finsetSum_apply]
  have hterm : ∀ k : ℕ,
      (c k • (Finsupp.single k (1 : R) - a k • Finsupp.single (k + 1) (1 : R))) j =
        (if k = j then c k else 0) - (if k + 1 = j then c k * a k else 0) := by
    intro k
    rw [Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_sub, ← mul_smul]
    simp only [smul_eq_mul]
    by_cases h1 : k = j
    · subst h1
      simp [Finsupp.single_eq_same]
    · by_cases h2 : k + 1 = j
      · subst h2
        simp [Finsupp.single_eq_same]
      · simp [h1, h2]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib]
  congr 1
  · by_cases hj : j < m
    · rw [if_pos hj, Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
    · rw [if_neg hj, Finset.sum_eq_zero]
      intro k hk
      have hkj : k ≠ j := by have := Finset.mem_range.mp hk; omega
      simp [hkj]
  · by_cases hj : 0 < j ∧ j - 1 < m
    · rw [if_pos hj, Finset.sum_eq_single (j - 1)]
      · have : j - 1 + 1 = j := by omega
        simp [this]
      · intro k _ hk
        have : k + 1 ≠ j := by omega
        simp [this]
      · intro hnot; exact absurd (Finset.mem_range.mpr hj.2) hnot
    · rw [if_neg hj, Finset.sum_eq_zero]
      intro k hk
      have hklt : k < m := Finset.mem_range.mp hk
      have : k + 1 ≠ j := by omega
      simp [this]

end MO229179Proof

open OMA.S_mo_229179 MO229179Proof in
theorem OMA.solution : type_of% @OMA.S_mo_229179.main := by
  intro R _
  constructor
  · -- (→) Left T-nilpotence of J(R) implies generalized Nakayama's lemma for all left R-modules.
    intro htnil M _ _ htop
    refine subsingleton_iff.mpr fun x y => ?_
    by_contra hxy
    have hm0 : x - y ≠ 0 := sub_ne_zero.mpr hxy
    -- Inductively build a sequence a_k ∈ J(R) and m_k ∈ M with (seqProd a k) • m_k ≠ 0.
    let Step := {pm : R × M // pm.1 • pm.2 ≠ 0}
    have hnext : ∀ s : Step, ∃ a ∈ jacobsonRadical R, ∃ y : M, (s.1.1 * a) • y ≠ 0 := by
      intro s
      have hmem : s.1.2 ∈ smulSubmodule (jacobsonRadical R) M := htop.symm ▸ trivial
      exact exists_step_of_mem_smulSubmodule hmem s.1.1 s.2
    let stepA : Step → R := fun s => (hnext s).choose
    have hstepA_mem : ∀ s : Step, stepA s ∈ jacobsonRadical R := fun s => (hnext s).choose_spec.1
    let stepM : Step → M := fun s => (hnext s).choose_spec.2.choose
    have hstep_ne : ∀ s : Step, (s.1.1 * stepA s) • stepM s ≠ 0 :=
      fun s => (hnext s).choose_spec.2.choose_spec
    let seq : ℕ → Step := Nat.rec ⟨(1, x - y), by simpa using hm0⟩
      fun _ s => ⟨(s.1.1 * stepA s, stepM s), hstep_ne s⟩
    let a : ℕ → R := fun k => stepA (seq k)
    have ha_mem : ∀ k : ℕ, a k ∈ jacobsonRadical R := fun k => hstepA_mem (seq k)
    have hprod_eq : ∀ k : ℕ, (seq k).1.1 = seqProd a k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        change (seq k).1.1 * stepA (seq k) = seqProd a k * a k
        rw [ih]
    rcases htnil a ha_mem with ⟨n, hn⟩
    have hne : (seq n).1.1 • (seq n).1.2 ≠ 0 := (seq n).2
    rw [hprod_eq n, hn, zero_smul] at hne
    exact hne rfl
  · -- (←) Generalized Nakayama's lemma implies J(R) is left T-nilpotent (Bass's free module quotient).
    intro hnak a ha
    let F := ℕ →₀ R
    let gen : Set F :=
      Set.range fun k : ℕ => Finsupp.single k (1 : R) - a k • Finsupp.single (k + 1) (1 : R)
    let N : Submodule R F := Submodule.span R gen
    let M := F ⧸ N
    have hM_top : smulSubmodule (jacobsonRadical R) M = ⊤ := by
      rw [eq_top_iff]
      intro m hm
      clear hm
      rcases Submodule.Quotient.mk_surjective N m with ⟨f, rfl⟩
      induction f using Finsupp.induction_linear with
      | zero => simp
      | add f₁ f₂ ih₁ ih₂ =>
        rw [Submodule.Quotient.mk_add]
        exact Submodule.add_mem _ ih₁ ih₂
      | single k r =>
        have hrel : Finsupp.single k (1 : R) - a k • Finsupp.single (k + 1) (1 : R) ∈ N :=
          Submodule.subset_span ⟨k, rfl⟩
        have hq : Submodule.Quotient.mk (p := N) (Finsupp.single k (1 : R)) =
            a k • Submodule.Quotient.mk (p := N) (Finsupp.single (k + 1) (1 : R)) := by
          rw [← Submodule.Quotient.mk_smul, eq_comm, Submodule.Quotient.eq, ← neg_sub]
          exact N.neg_mem hrel
        have hsingle_eq : Finsupp.single k r = r • Finsupp.single k (1 : R) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hsingle_eq, Submodule.Quotient.mk_smul, hq, ← mul_smul]
        exact Submodule.subset_span ⟨r * a k, mul_mem_jacobsonRadical (ha k),
          Submodule.Quotient.mk (Finsupp.single (k + 1) (1 : R)), rfl⟩
    have hsub : Subsingleton M := hnak M hM_top
    have he0_mem : Finsupp.single 0 (1 : R) ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero]
      exact Subsingleton.elim _ _
    rcases mem_rel_span_iff_exists_sum a he0_mem with ⟨m, c, hm⟩
    have heval : ∀ j : ℕ,
        (Finsupp.single 0 (1 : R)) j =
          (if j < m then c j else 0) - (if 0 < j ∧ j - 1 < m then c (j - 1) * a (j - 1) else 0) := by
      intro j
      rw [hm, eval_rel_sum]
    have hc_eq : ∀ j : ℕ, j < m → c j = seqProd a j := by
      intro j
      induction j with
      | zero =>
        intro h0m
        have h0 := heval 0
        simp [h0m] at h0
        exact h0.symm
      | succ j ih =>
        intro hjm
        have h1 := heval (j + 1)
        rw [Finsupp.single_eq_of_ne (Nat.succ_ne_zero j), if_pos hjm,
          if_pos ⟨Nat.succ_pos j, by omega⟩] at h1
        simp only [Nat.add_sub_cancel] at h1
        have hsub0 : c (j + 1) = c j * a j := sub_eq_zero.mp h1.symm
        rw [hsub0, ih (by omega), seqProd]
    refine ⟨m, ?_⟩
    cases m with
    | zero =>
      have h0 := heval 0
      simp only [Finsupp.single_eq_same, lt_self_iff_false, and_self, ↓reduceIte, sub_zero] at h0
      exact h0
    | succ m' =>
      have hm_eval := heval (m' + 1)
      rw [Finsupp.single_eq_of_ne (Nat.succ_ne_zero m'), if_neg (lt_irrefl _),
        if_pos ⟨Nat.succ_pos m', Nat.lt_succ_self m'⟩] at hm_eval
      simp only [Nat.add_sub_cancel, zero_sub] at hm_eval
      have h0 : c m' * a m' = 0 := neg_eq_zero.mp hm_eval.symm
      rw [hc_eq m' (Nat.lt_succ_self m')] at h0
      exact h0
