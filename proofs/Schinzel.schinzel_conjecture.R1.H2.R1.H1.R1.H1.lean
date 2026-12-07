import OMAReductions.R_Schinzel_schinzel_conjecture_R1_H2_R1_H1_R1
open Finset

-- Proof of Schinzel.schinzel_conjecture.R1.H2.R1.H1.R1.H1

/-!
Proves `Schinzel.schinzel_conjecture.R1.H2.R1.H1.R1.H1`: collapses the single-polynomial
non-linear Bunyakovsky case to a canonical degree `≥ 2` irreducible polynomial with nonzero
constant term and positive prime evaluations.
-/

open Polynomial

private lemma coeff_zero_ne_zero_of_irreducible_deg_ge_two {f : ℤ[X]}
    (hdeg : 2 ≤ f.natDegree) (hirr : Irreducible f) : f.coeff 0 ≠ 0 := by
  intro hc0
  obtain ⟨g, hfg⟩ := Polynomial.X_dvd_iff.mpr hc0
  rcases hirr.isUnit_or_isUnit hfg with hXu | hgu
  · obtain ⟨v, hv⟩ := hXu.exists_right_inv
    have hev := congrArg (Polynomial.eval 0) hv
    simp only [eval_mul, eval_X, zero_mul, eval_one] at hev
    exact zero_ne_one hev
  · obtain ⟨v, hv⟩ := hgu.exists_right_inv
    have hg0 : g ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hv
      exact zero_ne_one hv
    have hv0 : v ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hv
      exact zero_ne_one hv
    have hsum : g.natDegree + v.natDegree = 0 := by
      rw [← natDegree_mul hg0 hv0, hv, natDegree_one]
    have hgdeg : g.natDegree = 0 := by omega
    have hfdeg : f.natDegree ≤ (X : ℤ[X]).natDegree + g.natDegree := by
      rw [hfg]; exact natDegree_mul_le
    rw [natDegree_X, hgdeg] at hfdeg
    omega

theorem OMA.solution : OMA.R_Schinzel_schinzel_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro hbun fs hfs hsch hcard hnot1
  have hne : fs.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    exact hnot1 (fun f hf => absurd (hemp ▸ hf) (notMem_empty f))
  have hcard1 : fs.card = 1 := by
    have hpos : 0 < fs.card := card_pos.2 hne
    omega
  obtain ⟨f, rfl⟩ := card_eq_one.1 hcard1
  have hfB : BunyakovskyCondition f := hfs f (mem_singleton_self f)
  obtain ⟨hdeg1, hirr, hlead⟩ := hfB
  have hf0 : f ≠ 0 := by
    intro h0
    rw [h0, leadingCoeff_zero] at hlead
    exact lt_irrefl 0 hlead
  have hnat1 : 1 ≤ f.natDegree := by
    rw [degree_eq_natDegree hf0] at hdeg1
    exact_mod_cast hdeg1
  have hnat_ne1 : f.natDegree ≠ 1 := by
    intro h1
    exact hnot1 (fun g hg => by rw [mem_singleton.1 hg]; exact h1)
  have hdeg2 : 2 ≤ f.natDegree := by omega
  have hc0 : f.coeff 0 ≠ 0 := coeff_zero_ne_zero_of_irreducible_deg_ge_two hdeg2 hirr
  have hsch1 : ∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ (p : ℤ) ∣ f.eval (n : ℤ) := by
    intro p hp
    obtain ⟨n, hn⟩ := hsch p hp
    exact ⟨n, hn f (mem_singleton_self f)⟩
  apply Set.infinite_coe_iff.2
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hn, q, hqp, hfq⟩ := hbun f hdeg2 hirr hlead hc0 hsch1 (N + 1)
  refine ⟨n, ?_, by omega⟩
  intro g hg
  rw [mem_singleton.1 hg, hfq, Int.natAbs_natCast]
  exact hqp
