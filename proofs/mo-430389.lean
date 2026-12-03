import OMAStatements.S_mo_430389
import Mathlib


open OMA.S_mo_430389 Filter in
theorem OMA.W290.aux430 : type_of% @OMA.S_mo_430389.main := by
  intro u f hu hlim
  classical
  let S : I × I → Set ℕ := fun p =>
    {N | ∀ m ≥ N, ∀ n ≥ N, dist (u m p.1) (u n p.1) ≤ p.2.val / 2}
  have hSup : ∀ p N N', N ∈ S p → N ≤ N' → N' ∈ S p := by
    intro p N N' hN hle m hm n hn
    exact hN m (le_trans hle hm) n (le_trans hle hn)
  have hSne : ∀ p : I × I, 0 < p.2.val → (S p).Nonempty := by
    intro p hp
    have hc : CauchySeq (fun n => u n p.1) := (hlim p.1).cauchySeq
    rw [Metric.cauchySeq_iff] at hc
    obtain ⟨N, hN⟩ := hc (p.2.val / 2) (by linarith)
    exact ⟨N, fun m hm n hn => (hN m hm n hn).le⟩
  refine ⟨fun p => if p.2.val = 0 then 0 else sInf (S p), ?_, ?_⟩
  · intro p y hy
    by_cases hp : p.2.val = 0
    · simp [hp] at hy
    · simp only [hp, if_false] at hy
      have hpos : 0 < p.2.val := lt_of_le_of_ne p.2.2.1 (Ne.symm hp)
      have hyS : y ∉ S p := fun h => absurd (Nat.sInf_le h) (not_le.mpr hy)
      simp only [S, Set.mem_setOf_eq, not_forall, not_le] at hyS
      obtain ⟨m, hm, n, hn, hmn⟩ := hyS
      have hcont : Continuous (fun q : I × I => dist (u m q.1) (u n q.1) - q.2.val / 2) := by
        have h1 : Continuous (fun q : I × I => u m q.1) := (hu m).comp continuous_fst
        have h2 : Continuous (fun q : I × I => u n q.1) := (hu n).comp continuous_fst
        have h3 : Continuous (fun q : I × I => q.2.val) := continuous_subtype_val.comp continuous_snd
        exact (h1.dist h2).sub (h3.div_const 2)
      have hcont2 : Continuous (fun q : I × I => q.2.val) := continuous_subtype_val.comp continuous_snd
      have e1 : ∀ᶠ q in nhds p, 0 < dist (u m q.1) (u n q.1) - q.2.val / 2 :=
        hcont.continuousAt.eventually (lt_mem_nhds (by linarith))
      have e2 : ∀ᶠ q in nhds p, 0 < q.2.val :=
        hcont2.continuousAt.eventually (lt_mem_nhds hpos)
      filter_upwards [e1, e2] with q hq1 hq2
      have hq0 : q.2.val ≠ 0 := ne_of_gt hq2
      simp only [hq0, if_false]
      have hmem : sInf (S q) ∈ S q := Nat.sInf_mem (hSne q hq2)
      by_contra hcon
      have hle : sInf (S q) ≤ y := not_lt.mp hcon
      have hyq : y ∈ S q := hSup q _ _ hmem hle
      have := hyq m hm n hn
      linarith
  · intro x ε hε m hm
    have hε0 : ε.val ≠ 0 := ne_of_gt hε
    simp only [hε0, if_false] at hm
    have hmem : sInf (S (x, ε)) ∈ S (x, ε) := Nat.sInf_mem (hSne (x, ε) hε)
    have hmS : m ∈ S (x, ε) := hSup _ _ _ hmem hm
    have hle : dist (u m x) (f x) ≤ ε.val / 2 := by
      have ht : Tendsto (fun n => dist (u m x) (u n x)) atTop (nhds (dist (u m x) (f x))) :=
        tendsto_const_nhds.dist (hlim x)
      refine le_of_tendsto ht ?_
      filter_upwards [eventually_ge_atTop m] with n hn
      exact hmS m le_rfl n hn
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_430389.main := OMA.W290.aux430
