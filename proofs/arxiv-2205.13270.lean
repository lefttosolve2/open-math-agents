import OMAStatements.S_arxiv_2205_13270
import Mathlib

namespace OMA.P_arxiv_2205_13270
open OMA.S_arxiv_2205_13270 SimpleGraph

theorem subval {k : ℕ} (a b : Fin k) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else k + a.val - b.val := by
  split_ifs with h
  · exact Fin.coe_sub_iff_le.mpr (Fin.le_iff_val_le_val.mpr h)
  · exact Fin.coe_sub_iff_lt.mpr (Fin.lt_iff_val_lt_val.mpr (by omega))

theorem tri_free {k : ℕ} (hk : 5 ≤ k) (a b c : Fin k) (hab : (cycleGraph k).Adj a b)
    (hac : (cycleGraph k).Adj a c) (hbc : (cycleGraph k).Adj b c) : False := by
  rw [cycleGraph_adj', subval, subval] at hab hac hbc
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  split_ifs at hab hac hbc <;> omega

variable {k : ℕ} {V : Type*} {G : SimpleGraph V} (φ : G →g wheel k)

theorem tri_G (hk : 5 ≤ k) {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (ha : φ a ≠ none) (hb : φ b ≠ none) (hc : φ c ≠ none) : False := by
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp ha
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hb
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp hc
  have h1 := φ.map_rel hab
  have h2 := φ.map_rel hac
  have h3 := φ.map_rel hbc
  rw [hx, hy] at h1
  rw [hx, hz] at h2
  rw [hy, hz] at h3
  exact tri_free hk x y z h1 h2 h3

def psi : G.induce {v | φ v ≠ none} →g cycleGraph k where
  toFun v := (φ v.1).get (Option.isSome_iff_ne_none.mpr v.2)
  map_rel' := by
    intro v w h
    have h' := φ.map_rel (show G.Adj v.1 w.1 from h)
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp v.2
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp w.2
    have e1 : (φ v.1).get (Option.isSome_iff_ne_none.mpr v.2) = a := by simp [ha]
    have e2 : (φ w.1).get (Option.isSome_iff_ne_none.mpr w.2) = b := by simp [hb]
    rw [e1, e2]
    rw [ha, hb] at h'
    exact h'

def wheelColoring (hk : 2 ≤ k) : (wheel k).Coloring (Fin 4) :=
  Coloring.mk (fun x => match x with
    | none => 3
    | some a => (cycleGraph.tricoloring k hk a).castSucc) (by
    intro x y h
    cases x with
    | none =>
      cases y with
      | none => exact absurd h id
      | some b =>
        simp only
        exact (Fin.castSucc_lt_last _).ne'
    | some a =>
      cases y with
      | none =>
        simp only
        exact (Fin.castSucc_lt_last _).ne
      | some b =>
        simp only
        intro he
        exact (cycleGraph.tricoloring k hk).valid h (Fin.castSucc_injective _ he))

end OMA.P_arxiv_2205_13270

open SimpleGraph OMA.S_arxiv_2205_13270 OMA.P_arxiv_2205_13270 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2205_13270.main := by
  intro k hk _ V G φ
  classical
  refine ⟨⟨(wheelColoring (by omega)).comp φ⟩, ?_, ?_, ⟨psi φ⟩,
    ⟨(cycleGraph.tricoloring k (by omega)).comp (psi φ)⟩, ?_⟩
  · intro s hs
    have hnone : (s.filter (fun v => φ v = none)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [Finset.mem_filter] at ha hb
      by_contra hne
      have hadj := hs.isClique ha.1 hb.1 hne
      have := φ.map_rel hadj
      rw [ha.2, hb.2] at this
      exact this
    have hsome : 3 ≤ (s.filter (fun v => φ v ≠ none)).card := by
      have h := Finset.card_filter_add_card_filter_not (s := s) (fun v => φ v = none)
      rw [hs.card_eq] at h
      simp only [ne_eq] at h ⊢
      omega
    obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq hsome
    have htcl : G.IsNClique 3 t :=
      ⟨hs.isClique.subset (fun x hx => (Finset.mem_filter.mp (hts hx)).1), htc⟩
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp htcl
    have hm : ∀ x ∈ ({a, b, c} : Finset V), φ x ≠ none := fun x hx =>
      (Finset.mem_filter.mp (hts hx)).2
    exact tri_G φ hk hab hac hbc (hm a (by simp)) (hm b (by simp)) (hm c (by simp))
  · intro v hv w hw hne hadj
    have := φ.map_rel hadj
    rw [show φ v = none from hv, show φ w = none from hw] at this
    exact this
  · intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.mp hs
    exact tri_G φ hk hab hac hbc a.2 b.2 c.2
