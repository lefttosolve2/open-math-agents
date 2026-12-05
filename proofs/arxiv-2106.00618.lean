import OMAStatements.S_arxiv_2106_00618
import Mathlib

open Set Filter OMA.S_arxiv_2106_00618
open scoped Topology

private lemma base (u : Ultrafilter ℕ) : (𝓝 u).HasBasis (fun s : Set ℕ => s ∈ u) (fun s => {v | s ∈ v}) := by
  constructor
  intro t
  constructor
  · intro ht
    obtain ⟨o, hot, ho, huo⟩ := mem_nhds_iff.mp ht
    have aux : ∀ o : Set (Ultrafilter ℕ), TopologicalSpace.GenerateOpen (ultrafilterBasis ℕ) o →
        ∀ v ∈ o, ∃ s : Set ℕ, s ∈ v ∧ {w : Ultrafilter ℕ | s ∈ w} ⊆ o := by
      intro o ho
      induction ho with
      | basic s hs =>
          obtain ⟨a, rfl⟩ := hs
          intro v hv
          exact ⟨a, hv, Subset.rfl⟩
      | univ => intro v _; exact ⟨univ, univ_mem, subset_univ _⟩
      | inter a b ia ib ha hb =>
          intro v hv
          obtain ⟨s, hs, hsa⟩ := ha v hv.1
          obtain ⟨t, ht, htb⟩ := hb v hv.2
          exact ⟨s ∩ t, inter_mem hs ht, fun w hw => ⟨hsa ((inter_mem_iff (f := (w : Filter ℕ))).mp hw).1, htb ((inter_mem_iff (f := (w : Filter ℕ))).mp hw).2⟩⟩
      | sUnion f hf ih =>
          intro v hv
          obtain ⟨a, ha, hva⟩ := mem_sUnion.mp hv
          obtain ⟨s, hs, h⟩ := ih a ha v hva
          exact ⟨s, hs, h.trans (subset_sUnion_of_mem ha)⟩
    obtain ⟨s, hs, h⟩ := aux o ho u huo
    exact ⟨s, hs, h.trans hot⟩
  · rintro ⟨s, hs, h⟩
    have ho : IsOpen ({v : Ultrafilter ℕ | s ∈ v} : Set (Ultrafilter ℕ)) :=
      TopologicalSpace.isOpen_generateFrom_of_mem (⟨s, rfl⟩ : {v : Ultrafilter ℕ | s ∈ v} ∈ ultrafilterBasis ℕ)
    exact mem_of_superset (ho.mem_nhds hs) h

private lemma sb (S : Set FreeUltrafilter) (u : S) : (𝓝 u).HasBasis (fun s : Set ℕ => s ∈ u.val.val) (fun s => {v : S | s ∈ v.val.val}) := by
  have hh : (𝓝 u.val).HasBasis (fun s : Set ℕ => s ∈ u.val.val) (fun s => {v : FreeUltrafilter | s ∈ v.val}) := by
    change (𝓝 (⟨u.val.val, u.val.property⟩ : {v : Ultrafilter ℕ // ∀ n : ℕ, v ≠ pure n})).HasBasis _ _
    rw [nhds_subtype {v : Ultrafilter ℕ | ∀ n : ℕ, v ≠ pure n} u.val]
    exact (base u.val.val).comap Subtype.val
  rw [nhds_subtype S u]
  exact hh.comap Subtype.val

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_00618.main := by
  classical
  intro S hS
  constructor
  · rintro ⟨A, hm, hd⟩
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro u
    apply isOpen_iff_mem_nhds.mpr
    rintro v (rfl : v = u)
    apply (sb S v).mem_iff.mpr
    refine ⟨A v, hm v, ?_⟩
    intro w hw
    by_contra hn
    have d := hd (show w ≠ v from hn)
    have hi := Filter.inter_mem (f := (w.val.val : Filter ℕ)) (hm w) hw
    obtain ⟨x, hx, hy⟩ := Filter.nonempty_of_mem hi
    exact disjoint_left.mp d hx hy
  · intro hd
    have H (u : S) := (sb S u).mem_iff.mp ((discreteTopology_iff_isOpen_singleton.mp hd u).mem_nhds (mem_singleton u))
    choose A hm ha using H
    letI := hS.toEncodable
    let L (u : S) := {v : S | Encodable.encode v < Encodable.encode u}
    have hf (u : S) : (L u).Finite := (finite_lt_nat (Encodable.encode u)).preimage Encodable.encode_injective.injOn
    let B (u : S) := A u ∩ ⋂ v ∈ L u, (A v)ᶜ
    refine ⟨B, ?_, ?_⟩
    · intro u
      apply Filter.inter_mem (f := (u.val.val : Filter ℕ)) (hm u)
      apply (Filter.biInter_mem (hf u)).mpr
      intro v hv
      apply Ultrafilter.compl_mem_iff_notMem.mpr
      intro h
      have eq : u = v := ha v h
      subst v
      grind
    · have aux {u v : S} (h : Encodable.encode u < Encodable.encode v) : Disjoint (B u) (B v) := by
        apply disjoint_left.mpr
        intro x hx hy
        exact (mem_iInter₂.mp hy.2 u h) hx.1
      intro u v hn
      rcases lt_or_gt_of_ne (Encodable.encode_injective.ne hn) with h|h
      · exact aux h
      · exact (aux h).symm
