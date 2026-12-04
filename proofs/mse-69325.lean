import OMAStatements.S_mse_69325
import Mathlib.Tactic

namespace D8Golfers
open OMA.S_mse_69325

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def schedule : Option (ZMod 5) → Golfer → ZMod 5
  | none,p => p.1
  | some m,p => p.2-m*p.1

lemma group_size : ∀ d b, (Finset.univ.filter fun p => schedule d p=b).card=5 := by
  decide +kernel

lemma unique (d e : Option (ZMod 5)) (hde : d ≠ e) (p q : Golfer)
    (hd : schedule d p=schedule d q) (he : schedule e p=schedule e q) : p=q := by
  cases d with
  | none =>
    cases e with
    | none => exact False.elim (hde rfl)
    | some m =>
      change p.1=q.1 at hd
      change p.2-m*p.1=q.2-m*q.1 at he
      apply Prod.ext hd
      simpa only [hd,sub_left_inj] using he
  | some m =>
    cases e with
    | none =>
      change p.1=q.1 at he
      change p.2-m*p.1=q.2-m*q.1 at hd
      apply Prod.ext he
      simpa only [he,sub_left_inj] using hd
    | some n =>
      have hmn : m ≠ n := fun h => hde (congrArg some h)
      change p.2-m*p.1=q.2-m*q.1 at hd
      change p.2-n*p.1=q.2-n*q.1 at he
      have hz : (m-n)*(p.1-q.1)=0 := by linear_combination he-hd
      have hx : p.1=q.1 := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hmn))
      apply Prod.ext hx
      simpa only [hx,sub_left_inj] using hd

lemma upper {D : Type} [Fintype D] (g : D → Golfer → ZMod 5) (hg : valid g) : Fintype.card D ≤ 6 := by
  classical
  let z : Golfer := (0,0)
  let P (d : D) : Finset Golfer := (Finset.univ.filter fun p => g d p=g d z).erase z
  have hc (d : D) : (P d).card=4 := by
    dsimp [P]
    rw [Finset.card_erase_of_mem (by simp)]
    rw [hg.1 d (g d z)]
  have hdisj (d : D) (_ : d ∈ (Finset.univ : Finset D)) (e : D) (_ : e ∈ (Finset.univ : Finset D))
      (hde : d ≠ e) : Disjoint (P d) (P e) := by
    apply Finset.disjoint_left.mpr
    intro p hp he
    have hn : p ≠ z := (Finset.mem_erase.mp hp).1
    have hd : g d p=g d z := (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2
    have he' : g e p=g e z := (Finset.mem_filter.mp (Finset.mem_erase.mp he).2).2
    exact hn (hg.2 d e hde p z hd he')
  have hu : (Finset.univ.biUnion P).card=4*Fintype.card D := by
    rw [Finset.card_biUnion hdisj]
    simp [hc,Nat.mul_comm]
  have hsub : Finset.univ.biUnion P ⊆ (Finset.univ : Finset Golfer).erase z := by
    intro p hp
    obtain ⟨d,hd,hp⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hp).1,Finset.mem_univ p⟩
  have hb := Finset.card_le_card hsub
  rw [hu] at hb
  norm_num [Finset.card_erase_of_mem (Finset.mem_univ z),Fintype.card_prod] at hb
  omega

end D8Golfers

theorem OMA.solution : type_of% @OMA.S_mse_69325.main := by
  constructor
  · exact ⟨D8Golfers.schedule,D8Golfers.group_size,D8Golfers.unique⟩
  · intro D instD g hg
    exact D8Golfers.upper g hg
