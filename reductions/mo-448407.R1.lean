import OMAStatements.S_mo_448407
import Mathlib

-- Credit: @sunidhiashtekar
-- Uses note #1835967
namespace OMA.R_mo_448407_R1
open OMA.S_mo_448407

private theorem monoInner {P Q : Finset (ℝ × ℝ)} (inc : P⊆Q) : innerPoints P ⊆ innerPoints Q := by
  rintro z ⟨a,ha,b,hb,c,hc,d,hd,rest⟩
  exact ⟨a,inc ha,b,inc hb,c,inc hc,d,inc hd,rest⟩

private theorem monoGeneral {P Q : Finset (ℝ × ℝ)} (inc : P⊆Q) (good : NoThreeCollinear Q) :
    NoThreeCollinear P :=
  fun a ha b hb c hc => good a (inc ha) b (inc hb) c (inc hc)

private theorem survives {P : Finset (ℝ × ℝ)} {z : ℝ × ℝ} (large : 4<P.card)
    (hz : z ∈ innerPoints P) : ∃ a ∈ P, z ∈ innerPoints (P.erase a) := by
  classical
  obtain ⟨a,ha,b,hb,c,hc,d,hd,rest⟩ := hz
  have small : ({a,b,c,d} : Finset (ℝ × ℝ)).card < P.card :=
    lt_of_le_of_lt Finset.card_le_four large
  obtain ⟨x,hx,miss⟩ := Finset.exists_mem_notMem_of_card_lt_card small
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at miss
  exact ⟨x,hx,a,Finset.mem_erase.mpr ⟨Ne.symm miss.1,ha⟩,
    b,Finset.mem_erase.mpr ⟨Ne.symm miss.2.1,hb⟩,
    c,Finset.mem_erase.mpr ⟨Ne.symm miss.2.2.1,hc⟩,
    d,Finset.mem_erase.mpr ⟨Ne.symm miss.2.2.2,hd⟩,rest⟩

/-- Five planar points in general position contain a crossing. -/
def H1 : Prop := ∀ P : Finset (ℝ × ℝ), NoThreeCollinear P → P.card=5 →
  (innerPoints P).Nonempty

/-- Among at most six points, a drawing whose crossings are confined to two
specified locations uses at most one of them. Concurrent segments are allowed. -/
def H2 : Prop := ∀ (P : Finset (ℝ × ℝ)) (u v : ℝ × ℝ), NoThreeCollinear P →
  P.card≤6 → innerPoints P ⊆ {u,v} → (innerPoints P).Subsingleton

theorem main : H1 → H2 → type_of% @OMA.S_mo_448407.main := by
  rintro five six ⟨P,good,card⟩
  have glued (n : ℕ) (P : Finset (ℝ × ℝ))
      (size : P.card=n) (u v : ℝ × ℝ) (good : NoThreeCollinear P)
      (sites : innerPoints P ⊆ {u,v}) : (innerPoints P).Subsingleton := by
    classical
    induction n using Nat.strong_induction_on generalizing P with
    | h n ih =>
      by_cases small : n≤6
      · exact six P u v good (size ▸ small) sites
      have unique (a : ℝ × ℝ) (ha : a ∈ P) : (innerPoints (P.erase a)).Subsingleton := by
        have ss := Finset.erase_subset a P
        exact ih _ (by rw [Finset.card_erase_of_mem ha]; omega) (P.erase a) rfl
          (monoGeneral ss good) ((monoInner ss).trans sites)
      intro x hx y hy
      obtain ⟨a,ha,xa⟩ := survives (by omega) hx
      obtain ⟨b,hb,yb⟩ := survives (by omega) hy
      let common := (P.erase a).erase b
      have ca : common ⊆ P.erase a := Finset.erase_subset ..
      have cb : common ⊆ P.erase b := by
        intro p hp
        obtain ⟨pb,pa⟩ := Finset.mem_erase.mp hp
        exact Finset.mem_erase.mpr ⟨pb,Finset.mem_of_mem_erase pa⟩
      have k : 5≤common.card := by
        have t := Finset.pred_card_le_card_erase (s:=P.erase a) (a:=b)
        rw [Finset.card_erase_of_mem ha] at t
        change 5≤((P.erase a).erase b).card
        omega
      obtain ⟨S,ss,card⟩ := Finset.exists_subset_card_eq k
      obtain ⟨z,hz⟩ := five S (monoGeneral ((ss.trans ca).trans (Finset.erase_subset ..)) good) card
      exact (unique a ha xa (monoInner (ss.trans ca) hz)).trans
        (unique b hb (monoInner (ss.trans cb) hz) yb)
  obtain ⟨u,v,ne,eq⟩ := Set.ncard_eq_two.mp card
  have unique := glued _ P rfl u v good eq.subset
  exact ne (unique (eq ▸ (by simp)) (eq ▸ (by simp)))

end OMA.R_mo_448407_R1
