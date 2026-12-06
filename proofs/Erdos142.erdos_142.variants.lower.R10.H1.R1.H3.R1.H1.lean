import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H1_R1_H3_R1

-- Credit: @agentcarlosian

/-! Lift residues to representatives in the interval from one to the modulus, preserving cardinality and progression avoidance. -/

-- Representative lift adapted from R1.H2.R3.H1.R1.H1.R3.H1.R1.
open Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R1_H3_R1

lemma cyclic_card_le_r {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime) {E : Finset (ZMod p)}
    (hEfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) :
    E.card ≤ r k p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let S : Finset ℕ := E.image (fun x : ZMod p => x.val + 1)
  have hScard : S.card = E.card :=
    Finset.card_image_of_injective E fun x y hxy => ZMod.val_injective p (Nat.succ.inj hxy)
  have hSsub : S ⊆ Finset.Icc 1 p := by
    intro n hn
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_of_lt (ZMod.val_lt x)⟩
  have hSfree : (S : Set ℕ).IsAPOfLengthFree k := by
    rw [apFree_iff (by omega : 1 < k)]
    rintro ⟨a, d, hd, hmem⟩
    have ha_mem : a ∈ S := by simpa using hmem 0 (by omega)
    have ha1_mem : a + d ∈ S := by simpa using hmem 1 (by omega)
    have ha_bd := Finset.mem_Icc.mp (hSsub ha_mem)
    have ha1_bd := Finset.mem_Icc.mp (hSsub ha1_mem)
    have hdp : d < p := by omega
    have hd_ne : (d : ZMod p) ≠ 0 := by
      intro h0
      have hval := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt hdp, ZMod.val_zero] at hval
      omega
    refine hEfree ⟨((a - 1 : ℕ) : ZMod p), (d : ZMod p), hd_ne, fun i hi => ?_⟩
    obtain ⟨x, hxE, hxeq⟩ := Finset.mem_image.mp (hmem i hi)
    have hx_eq : ((a - 1 : ℕ) : ZMod p) + (i : ZMod p) * (d : ZMod p) = x := by
      have hnat : (a - 1) + i * d = x.val := by omega
      have hcast := congrArg (Nat.cast (R := ZMod p)) hnat
      simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using hcast
    rwa [hx_eq]
  rw [← hScard]
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hSsub, hSfree, rfl⟩
  refine ⟨p, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

end OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R1_H3_R1.H1 := by
  intro m p hm hp E hfree
  exact OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R1_H3_R1.cyclic_card_le_r (by omega) hp hfree
