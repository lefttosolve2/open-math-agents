import OMAStatements.S_arxiv_1806_00457
import Mathlib

open OMA.S_arxiv_1806_00457

lemma f_ge {n i : ℕ} (f : Fin n ↪o Fin (n + 1))
    (hf : ∀ j : Fin n, j.val < i → (f j).val = j.val) (j : Fin n) :
    i ≤ (f j).val ↔ i ≤ j.val := by
  have hj := j.isLt
  constructor
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    have := hf j hlt
    omega
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    have hm : (f j).val < n := by omega
    have h1 := hf ⟨(f j).val, hm⟩ hlt
    have h2 : f ⟨(f j).val, hm⟩ = f j := Fin.ext h1
    have h3 := f.injective h2
    have h4 : (f j).val = j.val := congrArg Fin.val h3
    omega

lemma rowWeight_rename {c n i : ℕ} (f : Fin n ↪o Fin (n + 1))
    (hf : ∀ j : Fin n, j.val < i → (f j).val = j.val) (k : Fin c) (u : Exponents c n) :
    rowWeight i k (rename f u) = rowWeight i k u := by
  unfold rowWeight rename
  rw [Finsupp.support_embDomain, Finset.sup_map]
  refine Finset.sup_congr rfl fun e _ => ?_
  have h1 : (Finsupp.embDomain ((Function.Embedding.refl (Fin c)).prodMap f.toEmbedding) u)
      (((Function.Embedding.refl (Fin c)).prodMap f.toEmbedding) e) = u e :=
    Finsupp.embDomain_apply_self _ _ _
  have h2 : i ≤ (f e.2).val ↔ i ≤ e.2.val := f_ge f hf e.2
  show (if e.1 = k ∧ i ≤ (f e.2).val then
      (Finsupp.embDomain ((Function.Embedding.refl (Fin c)).prodMap f.toEmbedding) u)
        (((Function.Embedding.refl (Fin c)).prodMap f.toEmbedding) e) else 0) = _
  rw [h1]
  simp only [h2]

lemma weight_rename {c n i : ℕ} (f : Fin n ↪o Fin (n + 1))
    (hf : ∀ j : Fin n, j.val < i → (f j).val = j.val) (u : Exponents c n) :
    weight i (rename f u) = weight i u := by
  unfold weight
  exact Finset.sup_congr rfl fun k _ => rowWeight_rename f hf k u

lemma rowWeight_mono {c n i : ℕ} (k : Fin c) {u v : Exponents c n} (h : u ≤ v) :
    rowWeight i k u ≤ rowWeight i k v := by
  unfold rowWeight
  apply Finset.sup_le
  intro e he
  have hue : u e ≠ 0 := Finsupp.mem_support_iff.mp he
  have hle : u e ≤ v e := Finsupp.le_def.mp h e
  have hve : e ∈ v.support := Finsupp.mem_support_iff.mpr (by omega)
  refine le_trans ?_
    (Finset.le_sup (f := fun e => if e.1 = k ∧ i ≤ e.2.val then v e else 0) hve)
  show (if e.1 = k ∧ i ≤ e.2.val then u e else 0) ≤ (if e.1 = k ∧ i ≤ e.2.val then v e else 0)
  split_ifs
  · exact hle
  · exact le_rfl

lemma weight_mono {c n i : ℕ} {u v : Exponents c n} (h : u ≤ v) :
    weight i u ≤ weight i v := by
  unfold weight
  exact Finset.sup_mono_fun fun k _ => rowWeight_mono k h

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_00457.main := by
  intro c n i G H _ hG hH hiff
  have hform : ∀ w ∈ H, ∃ u ∈ G, ∃ f : Fin n ↪o Fin (n + 1),
      (∀ j : Fin n, j.val < i → (f j).val = j.val) ∧ rename f u = w := by
    intro w hw
    obtain ⟨u, hu, f, hf, hle⟩ := (hiff w).mp ⟨w, hw, le_rfl⟩
    obtain ⟨w', hw', hle'⟩ := (hiff (rename f u)).mpr ⟨u, hu, f, hf, le_rfl⟩
    have hww : w' = w := hH w' hw' w hw (le_trans hle' hle)
    subst hww
    exact ⟨u, hu, f, hf, le_antisymm hle hle'⟩
  have hA : ∀ w ∈ H, weight i w ≤ G.sup (weight i) := by
    intro w hw
    obtain ⟨u, hu, f, hf, rfl⟩ := hform w hw
    rw [weight_rename f hf]
    exact Finset.le_sup (f := weight i) hu
  have hB : ∀ u ∈ G, u ≠ 0 → (∀ e ∈ u.support, i ≤ e.2.val) →
      ∃ w ∈ H, w ≠ 0 ∧ (∀ e ∈ w.support, i ≤ e.2.val) ∧ weight i w ≤ weight i u := by
    intro u hu hu0 hsupp
    have hf0 : ∀ j : Fin n, j.val < i →
        ((Fin.castSuccOrderEmb : Fin n ↪o Fin (n + 1)) j).val = j.val :=
      fun j _ => rfl
    obtain ⟨w, hw, hle⟩ := (hiff (rename Fin.castSuccOrderEmb u)).mpr
      ⟨u, hu, Fin.castSuccOrderEmb, hf0, le_rfl⟩
    refine ⟨w, hw, ?_, ?_, ?_⟩
    · rintro rfl
      obtain ⟨u', hu', f', hf', hle'⟩ := (hiff 0).mp ⟨0, hw, le_rfl⟩
      have hu0' : u' = 0 := by
        ext e
        have h1 := Finsupp.le_def.mp hle'
          ((Function.Embedding.refl (Fin c)).prodMap f'.toEmbedding e)
        unfold rename at h1
        rw [Finsupp.embDomain_apply_self] at h1
        simpa using h1
      subst hu0'
      exact hu0 (hG 0 hu' u hu (Finsupp.le_def.mpr fun e => Nat.zero_le _)).symm
    · intro e he
      have hwe : w e ≠ 0 := Finsupp.mem_support_iff.mp he
      have hle_e : w e ≤ rename Fin.castSuccOrderEmb u e := Finsupp.le_def.mp hle e
      have hre : e ∈ (rename Fin.castSuccOrderEmb u).support :=
        Finsupp.mem_support_iff.mpr (by omega)
      unfold rename at hre
      rw [Finsupp.support_embDomain, Finset.mem_map] at hre
      obtain ⟨e0, he0, rfl⟩ := hre
      exact (f_ge Fin.castSuccOrderEmb hf0 e0.2).mpr (hsupp e0 he0)
    · calc weight i w ≤ weight i (rename Fin.castSuccOrderEmb u) := weight_mono hle
        _ = weight i u := weight_rename _ hf0 u
  constructor
  · intro k
    apply Finset.sup_le
    intro w hw
    obtain ⟨u, hu, f, hf, rfl⟩ := hform w hw
    rw [rowWeight_rename f hf]
    exact Finset.le_sup (f := rowWeight i k) hu
  · simp only [omegaWeight]
    split_ifs with hPH hPG hPG
    · apply Finset.le_inf'
      intro u hu
      rw [Finset.mem_filter] at hu
      obtain ⟨w, hw, hw0, hws, hle⟩ := hB u hu.1 hu.2.1 hu.2.2
      exact le_trans (Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hw, hw0, hws⟩)) hle
    · obtain ⟨w, hw⟩ := hPH
      exact le_trans (Finset.inf'_le _ hw) (hA w (Finset.mem_filter.mp hw).1)
    · exfalso
      obtain ⟨u, hu⟩ := hPG
      rw [Finset.mem_filter] at hu
      obtain ⟨w, hw, hw0, hws, _⟩ := hB u hu.1 hu.2.1 hu.2.2
      exact hPH ⟨w, Finset.mem_filter.mpr ⟨hw, hw0, hws⟩⟩
    · exact Finset.sup_le fun w hw => hA w hw
