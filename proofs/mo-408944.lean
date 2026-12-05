import OMAStatements.S_mo_408944
open OMA.S_mo_408944
open scoped BigOperators
open Finset
namespace OMAAux_S_mo_408944
open Finset
theorem main_aux :
    ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (src dst : E → V),
      G.Connected →
      (∀ e, G.Adj (src e) (dst e)) →
      (∀ v w, Relation.ReflTransGen (fun a b => ∃ e, src e = a ∧ dst e = b) v w) →
      (∀ v, #{e : E | src e = v} = #{e : E | dst e = v}) →
      let H : Finset V := univ.filter (fun v => 3 ≤ G.degree v)
      let N := ∑ v ∈ H, (#{e : E | src e = v} + #{e : E | dst e = v})
      ∃ S : Set V, (G.induce S).Connected ∧
        N ≤ 2 * #H * Nat.card {e : E // src e ∈ S ∧ dst e ∉ S}  := by
  intro V E _ _ _ G _ src dst hG hadj _ hbal H N
  classical
  rcases H.eq_empty_or_nonempty with h | h
  · refine ⟨Set.univ, ?_, ?_⟩
    · exact (SimpleGraph.induceUnivIso G).connected_iff.mpr hG
    · have : N = 0 := by simp only [N, h, Finset.sum_empty]
      rw [this]; exact Nat.zero_le _
  · obtain ⟨v, hv, hmax⟩ := H.exists_max_image (fun v => #{e : E | src e = v}) h
    refine ⟨{v}, ?_, ?_⟩
    · have : Nonempty ({v} : Set V) := ⟨⟨v, rfl⟩⟩
      refine ⟨fun a b => ?_⟩
      rw [Subsingleton.elim a b]
    · have hcard : Nat.card {e : E // src e ∈ ({v} : Set V) ∧ dst e ∉ ({v} : Set V)}
          = #{e : E | src e = v} := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        refine Nat.card_congr (Equiv.subtypeEquivRight fun e => ?_)
        simp only [Set.mem_singleton_iff]
        constructor
        · exact fun h => h.1
        · intro h
          refine ⟨h, fun h' => ?_⟩
          exact (hadj e).ne (h.trans h'.symm)
      rw [hcard]
      calc N = ∑ w ∈ H, 2 * #{e : E | src e = w} := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [← hbal w, two_mul]
        _ ≤ ∑ w ∈ H, 2 * #{e : E | src e = v} :=
            Finset.sum_le_sum fun w hw => Nat.mul_le_mul_left 2 (hmax w hw)
        _ = 2 * #H * #{e : E | src e = v} := by
            rw [Finset.sum_const, smul_eq_mul]; ring
end OMAAux_S_mo_408944

theorem OMA.solution : type_of% @OMA.S_mo_408944.main := by exact @OMAAux_S_mo_408944.main_aux
