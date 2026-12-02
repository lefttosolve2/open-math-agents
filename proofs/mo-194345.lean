import OMAStatements.S_mo_194345
import Mathlib

namespace D8GraphComplement
open OMA.S_mo_194345

def cp {n : ℕ} (G : SimpleGraph (Fin n)) (e : Finset (Fin n)) : Prop :=
  ∀ a ∈ e, ∀ b ∈ e, a ≠ b → G.Adj a b

lemma cp_compl {n : ℕ} (G : SimpleGraph (Fin n)) (e : Finset (Fin n))
    (he : e.card=2) : cp Gᶜ e ↔ ¬ cp G e := by
  classical
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp he
  simp [cp,SimpleGraph.compl_adj,hab,hab.symm,G.adj_comm]

lemma filter_sum {α : Type*} (U : Finset α) (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q]
    (h : ∀ a ∈ U, Q a ↔ ¬ P a) :
    (U.filter Q).card+(U.filter P).card=U.card := by
  classical
  have hf : U.filter Q=U.filter (fun a => ¬ P a) := by
    ext a
    simp only [Finset.mem_filter]
    exact and_congr_right (h a)
  rw [hf,add_comm]
  exact Finset.card_filter_add_card_filter_not P

open Classical in
lemma inner_filter {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) :
    inner G s=((s.powersetCard 2).filter (cp G)).card := by
  classical
  unfold OMA.S_mo_194345.inner
  apply congrArg Finset.card
  exact Finset.filter_congr (fun _ _ => Iff.rfl)

lemma inner_sum {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) :
    inner Gᶜ s+inner G s=s.card.choose 2 := by
  classical
  have h := filter_sum (s.powersetCard 2) (cp G) (cp Gᶜ) (fun e he =>
    cp_compl G e (Finset.mem_powersetCard.mp he).2)
  rw [inner_filter,inner_filter]
  simpa only [Finset.card_powersetCard] using h

lemma odd_inner {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n))
    (hs : s.card=3) : Odd (inner Gᶜ s) ↔ ¬ Odd (inner G s) := by
  have h := inner_sum G s
  rw [hs] at h
  norm_num at h
  simp only [Nat.odd_iff]
  omega

lemma edge_count {n : ℕ} (G : SimpleGraph (Fin n)) :
    numEdges Gᶜ=n.choose 2-numEdges G := by
  have h := inner_sum G Finset.univ
  change numEdges Gᶜ+numEdges G=(Finset.univ : Finset (Fin n)).card.choose 2 at h
  simp only [Finset.card_univ,Fintype.card_fin] at h
  omega

lemma triple_sum {n : ℕ} (G : SimpleGraph (Fin n)) :
    oddTriples Gᶜ+oddTriples G=n.choose 3 := by
  classical
  have h := filter_sum (Finset.univ.powersetCard 3)
    (fun s : Finset (Fin n) => Odd (inner G s))
    (fun s => Odd (inner Gᶜ s))
    (fun s hs => odd_inner G s (Finset.mem_powersetCard.mp hs).2)
  simpa only [oddTriples,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin] using h

lemma triple_count {n : ℕ} (G : SimpleGraph (Fin n)) :
    oddTriples Gᶜ=n.choose 3-oddTriples G := by
  have h := triple_sum G
  omega

lemma full : ∀ n e t : ℕ, e ≤ n.choose 2 → t ≤ n.choose 3 →
    count n e t=count n (n.choose 2-e) (n.choose 3-t) := by
  classical
  intro n e t he ht
  unfold count
  apply Finset.card_bij (fun G _ => Gᶜ)
  · intro G hG
    have hg := (Finset.mem_filter.mp hG).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_,?_⟩
    · rw [edge_count,hg.1]
    · rw [triple_count,hg.2]
  · intro G hG H hH h
    simpa only [compl_compl] using congrArg (fun K : SimpleGraph (Fin n) => Kᶜ) h
  · intro H hH
    have hh := (Finset.mem_filter.mp hH).2
    refine ⟨Hᶜ,?_,by simp⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_,?_⟩
    · rw [edge_count,hh.1,Nat.sub_sub_self he]
    · rw [triple_count,hh.2,Nat.sub_sub_self ht]
end D8GraphComplement

theorem OMA.solution : type_of% @OMA.S_mo_194345.main := D8GraphComplement.full
