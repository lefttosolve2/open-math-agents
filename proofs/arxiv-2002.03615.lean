import OMAStatements.S_arxiv_2002_03615

open Dynamics Filter Function
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_03615.main := by
  intro X _ _ f hf ε hε
  classical
  obtain ⟨b, _, hb, hcover⟩ := hf
  obtain ⟨C, _, hC⟩ := hcover (ε / 2) (by positivity)
  have hlarge : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - b)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hb)).comp tendsto_natCast_atTop_atTop
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hlarge.eventually_gt_atTop C)
  let n := max M 2
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) (le_max_right _ _)
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨S, hS, hcard⟩ := hC n hn
  have hsmall : S.card < n := by
    have hgt : C < (n : ℝ) ^ (1 - b) := hM n (le_max_left _ _)
    have hp := mul_lt_mul_of_pos_right hgt (Real.rpow_pos_of_pos hnR b)
    rw [← Real.rpow_add hnR, sub_add_cancel, Real.rpow_one] at hp
    exact_mod_cast hcard.trans_lt hp
  refine ⟨n, hn, fun x ↦ ?_⟩
  have hcoverOrbit (i : Fin n) : ∃ s : S,
      ∀ k < n, dist (f^[k] ((f.symm)^[i.val] x)) (f^[k] s.val) < ε / 2 := by
    obtain ⟨s, hs, hdist⟩ := hS (Set.mem_univ ((f.symm)^[i.val] x))
    exact ⟨⟨s, hs⟩, fun k hk ↦ mem_dynEntourage.mp hdist k hk⟩
  choose centre hcentre using hcoverOrbit
  have hnot : ¬ Injective centre := by
    intro hinj
    exact (not_le_of_gt hsmall) (by simpa using Fintype.card_le_of_injective centre hinj)
  have cancel (i : ℕ) : f^[i] ((f.symm)^[i] x) = x :=
    (show LeftInverse f f.symm from f.apply_symm_apply).iterate i x
  have ret (i j : Fin n) (hij : i < j) (heq : centre i = centre j) :
      ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ dist x (f^[k] x) ≤ ε := by
    refine ⟨j.val - i.val, by omega, by omega, ?_⟩
    have hi := hcentre i j.val j.isLt
    have hj := hcentre j j.val j.isLt
    rw [heq] at hi
    have hiter : f^[j.val] ((f.symm)^[i.val] x) = f^[j.val - i.val] x := by
      conv_lhs => rw [← Nat.sub_add_cancel (show i.val ≤ j.val from hij.le)]
      rw [iterate_add_apply, cancel]
    rw [hiter] at hi
    rw [cancel] at hj
    have htri := dist_triangle x (f^[j.val] (centre j).val) (f^[j.val - i.val] x)
    rw [dist_comm (f^[j.val] (centre j).val)] at htri
    linarith
  obtain ⟨i, j, hij, hne⟩ := not_injective_iff.mp hnot
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ret i j hlt hij
  · exact ret j i hgt hij.symm
