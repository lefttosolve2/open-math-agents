import OMAStatements.S_mo_435219

namespace OMA.Mo435219
open Finset

lemma no_blocks (n : ℕ) (hn : n=6 ∨ n=7) (a : Fin n) (B : Finset (Finset (Fin n)))
    (hB : ∀ s ∈ B, s.card=3 ∧ a∉s)
    (hu : ∀ b c : Fin n, a≠b → a≠c → b≠c →
      ∃! s : {s // s∈B}, b∈s.val ∧ c∈s.val) : False := by
  classical
  have uniq {b c : Fin n} {s t : Finset (Fin n)} (hs : s ∈ B) (ht : t ∈ B)
      (hsb : b ∈ s) (hsc : c ∈ s) (htb : b ∈ t) (htc : c ∈ t) (hne : b ≠ c) :
      s = t := by
    have hab : a ≠ b := fun h => (hB s hs).2 (h ▸ hsb)
    have hac : a ≠ c := fun h => (hB s hs).2 (h ▸ hsc)
    exact congrArg Subtype.val ((hu b c hab hac hne).unique
      (y₁ := ⟨s,hs⟩) (y₂ := ⟨t,ht⟩) ⟨hsb,hsc⟩ ⟨htb,htc⟩)
  rcases hn with rfl | rfl
  · let U := (univ : Finset (Fin 6)).erase a
    have heq : U.powersetCard 2 = B.biUnion (fun s => s.powersetCard 2) := by
      ext p
      simp only [mem_biUnion, mem_powersetCard]
      constructor
      · rintro ⟨hsub,hc⟩
        obtain ⟨b,c,hne,rfl⟩ := card_eq_two.mp hc
        have hb := (mem_erase.mp (hsub (show b ∈ ({b,c} : Finset _) by simp))).1
        have hd := (mem_erase.mp (hsub (show c ∈ ({b,c} : Finset _) by simp))).1
        obtain ⟨s,hs,_⟩ := hu b c (Ne.symm hb) (Ne.symm hd) hne
        exact ⟨s.val,s.property,by simpa [Finset.insert_subset_iff] using hs,hc⟩
      · rintro ⟨s,hs,hsub,hc⟩
        exact ⟨fun x hx => mem_erase.mpr ⟨fun he => (hB s hs).2 (he ▸ hsub hx), mem_univ _⟩,hc⟩
    have hdis : (B : Set (Finset (Fin 6))).PairwiseDisjoint (fun s => s.powersetCard 2) := by
      intro s hs t ht hn
      apply disjoint_left.mpr
      intro p hp hq
      obtain ⟨ps,pc⟩ := mem_powersetCard.mp hp
      obtain ⟨pt,_⟩ := mem_powersetCard.mp hq
      obtain ⟨b,c,hnc,rfl⟩ := card_eq_two.mp pc
      exact hn (uniq hs ht (ps (by simp)) (ps (by simp)) (pt (by simp)) (pt (by simp)) hnc)
    have hc := congrArg Finset.card heq
    rw [card_powersetCard, card_biUnion hdis] at hc
    have cs : ∀ s ∈ B, (s.powersetCard 2).card = 3 := by
      intro s hs
      rw [card_powersetCard,(hB s hs).1]
      decide
    simp only [sum_congr rfl cs, sum_const, Nat.nsmul_eq_mul] at hc
    have uh : U.card = 5 := by simp [U,card_erase_of_mem]
    rw [uh] at hc
    norm_num [Nat.choose] at hc
    omega
  · let b : Fin 7 := if a = 0 then 1 else 0
    have hab : a ≠ b := by by_cases h : a = 0 <;> simp [b,h]
    let T := B.filter (fun s => b ∈ s)
    let U := ((univ : Finset (Fin 7)).erase a).erase b
    have heq : U = T.biUnion (fun s => s.erase b) := by
      ext c
      simp only [U,T,mem_erase,mem_univ,and_true,mem_biUnion,mem_filter]
      constructor
      · rintro ⟨hcb,hca⟩
        obtain ⟨s,hs,_⟩ := hu b c hab (Ne.symm hca) (Ne.symm hcb)
        exact ⟨s.val,⟨s.property,hs.1⟩,hcb,hs.2⟩
      · rintro ⟨s,⟨hs,_⟩,hcb,hc⟩
        exact ⟨hcb,fun h => (hB s hs).2 (h ▸ hc)⟩
    have hdis : (T : Set (Finset (Fin 7))).PairwiseDisjoint (fun s => s.erase b) := by
      intro s hs t ht hn
      obtain ⟨hs,hsb⟩ := mem_filter.mp hs
      obtain ⟨ht,htb⟩ := mem_filter.mp ht
      apply disjoint_left.mpr
      intro c hc hd
      exact hn (uniq hs ht hsb (mem_erase.mp hc).2 htb (mem_erase.mp hd).2
        (Ne.symm (mem_erase.mp hc).1))
    have hc := congrArg Finset.card heq
    rw [card_biUnion hdis] at hc
    have cs : ∀ s ∈ T, (s.erase b).card = 2 := by
      intro s hs
      obtain ⟨hs,hsb⟩ := mem_filter.mp hs
      rw [card_erase_of_mem hsb, (hB s hs).1]
    simp only [sum_congr rfl cs,sum_const,Nat.nsmul_eq_mul] at hc
    have hu : U.card = 5 := by simp [U,card_erase_of_mem,hab.symm]
    rw [hu] at hc
    omega

end OMA.Mo435219

namespace OMA.Mo435219
open Finset OMA.S_mo_435219

private def star {V : Type} [DecidableEq V] (a : V) (s : Finset V) :=
  s.image (fun b => ({a,b} : Finset V))

private lemma mem_star {V : Type} [DecidableEq V] {a b : V} (hab : a ≠ b)
    {s : Finset V} : ({a,b} : Finset V) ∈ star a s ↔ b ∈ s := by
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := mem_image.mp h
    have hb : b ∈ ({a,x} : Finset V) := he ▸ by simp
    rw [mem_insert, mem_singleton] at hb
    rcases hb with h | rfl
    · exact (hab h.symm).elim
    · exact hx
  · intro h; exact mem_image.mpr ⟨b,h,rfl⟩

private lemma star_at_corner {V : Type} [DecidableEq V] {f : Finset (Finset V)}
    (hf : IsIncidenceHexagon f) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hb : ({a,b} : Finset V) ∈ f) (hc : ({a,c} : Finset V) ∈ f) :
    ∃ s : Finset V, s.card = 3 ∧ a ∉ s ∧ b ∈ s ∧ c ∈ s ∧ f = star a s := by
  classical
  rcases hf with ⟨h3, h2, hinter, hbig⟩
  let p : Finset V := {a,b}
  let q : Finset V := {a,c}
  have hpq : p ≠ q := by
    intro eq
    have : b ∈ q := eq ▸ (by simp [p] : b ∈ p)
    simp [q,hab.symm,hbc] at this
  have one : ((f.erase p).erase q).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hpq.symm,hc⟩), card_erase_of_mem hb,h3]
  obtain ⟨r,hr⟩ := card_eq_one.mp one
  have hr' : r ∈ (f.erase p).erase q := hr ▸ mem_singleton_self _
  obtain ⟨hrq,hrp,hrf⟩ := (show r ≠ q ∧ r ≠ p ∧ r ∈ f by simpa [mem_erase] using hr')
  have heq : f = {p,q,r} := by
    calc f = insert p (f.erase p) := (insert_erase hb).symm
         _ = insert p (insert q ((f.erase p).erase q)) := by rw [insert_erase (mem_erase.mpr ⟨hpq.symm,hc⟩)]
         _ = _ := by rw [hr]
  have ha : a ∈ r := by
    by_contra hn
    obtain ⟨v,hv⟩ := hinter r hrf p hb hrp
    obtain ⟨w,hw⟩ := hinter r hrf q hc hrq
    have hbr : b ∈ r := by
      simp only [p,mem_inter,mem_insert,mem_singleton] at hv
      grind
    have hcr : c ∈ r := by
      simp only [q,mem_inter,mem_insert,mem_singleton] at hw
      grind
    have er : r = {b,c} := by
      symm
      apply eq_of_subset_of_card_le
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact hbr
        · exact mem_singleton.mp hx ▸ hcr
      · simp [h2 r hrf,hbc]
    have small : f.biUnion id ⊆ {a,b,c} := by simp [heq,p,q,er]
    have := card_le_card small
    simp [hab,hac,hbc] at this
    omega
  obtain ⟨u,v,huv,er⟩ := card_eq_two.mp (h2 r hrf)
  have aux : ∃ d, a ≠ d ∧ r = {a,d} := by
    simp only [er, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact ⟨v,huv,er⟩
    · exact ⟨u,huv.symm,er.trans (pair_comm _ _)⟩
  obtain ⟨d,had,ed⟩ := aux
  have hdb : d ≠ b := by rintro rfl; exact hrp ed
  have hdc : d ≠ c := by rintro rfl; exact hrq ed
  refine ⟨{b,c,d},?_,?_,by simp,by simp,?_⟩
  · simp [hbc,hdb.symm,hdc.symm]
  · simp [hab,hac,had]
  · simp [heq,p,q,ed,star]

private lemma star_eq {V : Type} [DecidableEq V] {a : V} {s t : Finset V}
    (hs : a ∉ s) (ht : a ∉ t) (h : star a s = star a t) : s = t := by
  ext b
  by_cases hab : a = b
  · subst b; simp [hs,ht]
  · rw [← mem_star hab, h, mem_star hab]

/-- The links of all labels in an all-dodecagonal list would have to be
Steiner triple systems. This conclusion uses the original incidence graph. -/
theorem blocks_of_all_dodecagons {n : ℕ} (a : Fin n) (h : AllDodecagons n) :
    ∃ B : Finset (Finset (Fin n)), (∀ s ∈ B, s.card = 3 ∧ a ∉ s) ∧
      ∀ b c : Fin n, a ≠ b → a ≠ c → b ≠ c →
        ∃! s : {s // s ∈ B}, b ∈ s.val ∧ c ∈ s.val := by
  classical
  obtain ⟨H,hH,hcorner⟩ := h
  let B : Finset (Finset (Fin n)) := univ.filter (fun s => s.card = 3 ∧ a ∉ s ∧ star a s ∈ H)
  have memB (s : Finset (Fin n)) : s ∈ B ↔ s.card = 3 ∧ a ∉ s ∧ star a s ∈ H := by simp [B]
  refine ⟨B,fun s hs => ⟨((memB s).mp hs).1,((memB s).mp hs).2.1⟩,?_⟩
  intro b c hab hac hbc
  obtain ⟨f,⟨hb,hc⟩,hu⟩ := hcorner a b c hab hac hbc
  obtain ⟨s,h3,ha,hbs,hcs,he⟩ := star_at_corner (hH _ f.property) hab hac hbc hb hc
  have hs : s ∈ B := (memB s).mpr ⟨h3,ha,he ▸ f.property⟩
  refine ⟨⟨s,hs⟩,⟨hbs,hcs⟩,?_⟩
  intro t ht
  obtain ⟨_,hat,hf⟩ := (memB _).mp t.property
  let g : {f // f ∈ H} := ⟨star a t.val,hf⟩
  have eg : g = f := hu g ⟨(mem_star hab).mpr ht.1,(mem_star hac).mpr ht.2⟩
  apply Subtype.ext
  exact star_eq hat ha ((congrArg Subtype.val eg).trans he)

end OMA.Mo435219

namespace OMA.Mo435219
open OMA.S_mo_435219

/-- The indicated polygons already exhaust both sides of every edge. -/
theorem noExtraFace {n extra : ℕ} (hn : n = 6 ∨ n = 7) (h : HasFaceInventory n extra) : extra = 0 := by
  obtain ⟨boundary, ht, hp, hd, hx⟩ := h
  have total : ∑ f, boundaryLength boundary f = 2 * edgeCount n := by
    simpa [boundaryLength, Fintype.card_prod, Nat.mul_comm] using
      Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ boundary
  have budget : (n.choose 3) * 3 + (n.choose 2) * (n - 2) + (n.choose 3) * 12 = 2 * edgeCount n := by
    rcases hn with rfl | rfl <;> decide
  simp only [Fintype.sum_sum_type, ht, hp, hd, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at total
  by_contra hnz
  have ei : Fin extra := ⟨0, Nat.pos_of_ne_zero hnz⟩
  have := Finset.single_le_sum (f := fun i : Fin extra => boundaryLength boundary (.inr (.inr (.inr i))))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ ei)
  have := hx ei
  omega

/-- The genus read from Euler's orientable-surface formula if the inventory is realizable. -/
theorem genusArithmetic :
    proposedEuler 6 0 = -5 ∧ proposedEuler 7 0 = -14 ∧
    (¬ ∃ g : ℕ, proposedEuler 6 0 = 2 - 2 * (g : ℤ)) ∧
    (∀ g : ℕ, proposedEuler 7 0 = 2 - 2 * (g : ℤ) ↔ g = 8) := by
  have h₆ : proposedEuler 6 0 = -5 := by decide
  have h₇ : proposedEuler 7 0 = -14 := by decide
  exact ⟨h₆, h₇, by rintro ⟨g, hg⟩; omega, by intro g; omega⟩

end OMA.Mo435219


open OMA.S_mo_435219 OMA.Mo435219 in
theorem OMA.solution : type_of% @OMA.S_mo_435219.main := by
  refine ⟨?_, fun _ _ hn h => noExtraFace hn h, genusArithmetic⟩
  intro n hn h
  obtain ⟨H, hH, _⟩ := h
  have hnpos : 0 < n := by omega
  let a : Fin n := ⟨0, hnpos⟩
  obtain ⟨B,hsize,hone⟩ := blocks_of_all_dodecagons a ⟨H,hH⟩
  exact no_blocks n hn a B hsize hone
