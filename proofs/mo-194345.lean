import OMAStatements.S_mo_194345
import Mathlib
open OMA.S_mo_194345 Finset
private theorem splitCount {α : Type*} (s : Finset α) (p q : α → Prop) {dp : DecidablePred p} {dq : DecidablePred q} (h : ∀ x ∈ s, q x ↔ ¬p x) : (@Finset.filter α p dp s).card + (@Finset.filter α q dq s).card = s.card := by
 classical
 have he : s.filter q = s.filter (fun x => ¬p x) := by
  ext x
  by_cases hx : x ∈ s
  · simp [hx, h x hx]
  · simp [hx]
 rw [he]
 exact card_filter_add_card_filter_not ..
private theorem innerC {n} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) : OMA.S_mo_194345.inner G s + OMA.S_mo_194345.inner Gᶜ s = s.card.choose 2 := by
 classical
 unfold OMA.S_mo_194345.inner
 rw [← card_powersetCard]
 apply splitCount
 intro x hx
 obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hx).2
 simp [SimpleGraph.compl_adj, hab, Ne.symm hab, G.adj_comm]
private theorem tripleC {n} (G : SimpleGraph (Fin n)) : OMA.S_mo_194345.oddTriples G + OMA.S_mo_194345.oddTriples Gᶜ = n.choose 3 := by
 classical
 unfold OMA.S_mo_194345.oddTriples
 have hc : ((univ : Finset (Fin n)).powersetCard 3).card = n.choose 3 := by simp
 rw [← hc]
 apply splitCount
 intro s hs
 have h := innerC G s
 rw [(mem_powersetCard.mp hs).2] at h
 norm_num at h
 simp only [Nat.odd_iff]
 omega
theorem OMA.solution : type_of% @OMA.S_mo_194345.main := by
 classical
 intro n e t he ht
 have H (G : SimpleGraph (Fin n)) : OMA.S_mo_194345.numEdges G + OMA.S_mo_194345.numEdges Gᶜ = n.choose 2 := by simpa [OMA.S_mo_194345.numEdges] using innerC G univ
 unfold OMA.S_mo_194345.count
 apply card_bij (fun G _ => Gᶜ)
 · intro G h; simp only [mem_filter,mem_univ,true_and] at *
   have := H G; have := tripleC G; constructor <;> omega
 · intro G _ K _ h; simpa using congrArg (fun x : SimpleGraph (Fin n) => xᶜ) h
 · intro K h; refine ⟨Kᶜ, ?_, compl_compl K⟩
   simp only [mem_filter,mem_univ,true_and] at *
   have := H K; have := tripleC K; constructor <;> omega