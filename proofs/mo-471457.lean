import OMAStatements.S_mo_471457
import Mathlib
open OMA.S_mo_471457 Set Filter Topology
private lemma chr (p q : M) : Chron p q ↔ p.1 < q.1 := by
  refine ⟨And.left, fun ht => ⟨ht, ?_⟩⟩
  obtain ⟨v, hv⟩ := (QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1:ℝ))) (q.2 - p.2)
  obtain ⟨n, hn⟩ := exists_nat_gt (-v)
  refine ⟨v + n, by linarith, ?_⟩
  have hz : ((n : ℝ) : C) = 0 := (AddCircle.coe_eq_zero_iff 1).2 ⟨n, by simp⟩
  rw [AddCircle.coe_add, hz, add_zero, hv]; abel
private def U : Set M := {p | ((p.1 : C) + p.2 ≠ 0) ∨ p.1 = 0}
private lemma good : PathOpen U := by
  intro I _ f hf hm
  let g : I → ℝ := fun t => t.val + f t.val
  have hg : Continuous g := continuous_subtype_val.add (continuousOn_iff_continuous_restrict.mp hf)
  have hc : Continuous (fun t : I => (g t : C)) := (AddCircle.continuous_mk' (1:ℝ)).comp hg
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  change ((t.val : C) + (f t.val : C) ≠ 0 ∨ t.val = 0) at ht
  change {s : I | (s.val : C) + (f s.val : C) ≠ 0 ∨ s.val = 0} ∈ 𝓝 t
  by_cases hz : (g t : C) = 0
  · have ht0 : t.val = 0 := ht.resolve_left (by simpa [g, AddCircle.coe_add] using not_not.mpr hz)
    have he := hg.continuousAt.eventually_mem (Ioo_mem_nhds (show g t - 1/2 < g t by linarith) (show g t < g t + 1/2 by linarith))
    filter_upwards [he] with s hs
    change _ ≠ _ ∨ _ = _
    by_cases h : (g s : C) = 0
    · have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ)) (a := g t - 1/2) (x := g s) (y := g t) ⟨hs.1.le, by linarith [hs.2]⟩ ⟨by linarith, by linarith⟩).mp (h.trans hz.symm)
      have mon : StrictMono g := fun x y hxy => add_lt_add hxy (hm x.property y.property hxy)
      exact Or.inr (by rw [mon.injective heq]; exact ht0)
    · exact Or.inl (by simpa [g, AddCircle.coe_add] using h)
  · filter_upwards [hc.continuousAt.eventually_mem (isClosed_singleton.isOpen_compl.mem_nhds (show (g t : C) ∈ ({0} : Set C)ᶜ from hz))] with s hs
    exact Or.inl (by simpa [g, AddCircle.coe_add] using hs)
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471457.main) := by
  intro h
  let e := (Homeomorph.refl ℝ).prodCongr (Homeomorph.neg C)
  have hh := (h e (fun p q => (chr p q).trans (chr (e p) (e q)).symm) U).mp good
  have ho := hh univ inferInstance id continuous_id.continuousOn (strictMono_id.strictMonoOn _)
  let j : ℝ → (univ : Set ℝ) := fun t => ⟨t, trivial⟩
  have hj : Continuous j := continuous_id.subtype_mk _
  have ho' := ho.preimage hj
  have he : j ⁻¹' {t : (univ : Set ℝ) | ((t.val, (id t.val : C)) : M) ∈ e ⁻¹' U} = {0} := by
    ext t; change ((t : C) + -(t : C) ≠ 0 ∨ t = 0) ↔ t = 0; simp
  simp_all
  exact not_isOpen_singleton 0 ho'
