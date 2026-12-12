import OMAStatements.S_mo_37621
import Mathlib

namespace OMA.P37621

open OMA.S_mo_37621 Order

lemma rank_pair_left (x y : ZFSet.{0}) : succ (succ x.rank) ≤ (ZFSet.pair x y).rank := by
  rw [ZFSet.pair, ZFSet.rank_pair, ZFSet.rank_singleton, ZFSet.rank_pair]
  exact le_max_left _ _

lemma rank_pair_right (x y : ZFSet.{0}) : succ (succ y.rank) ≤ (ZFSet.pair x y).rank := by
  rw [ZFSet.pair, ZFSet.rank_pair, ZFSet.rank_singleton, ZFSet.rank_pair]
  exact le_max_of_le_right (succ_le_succ (le_max_right _ _))

lemma rank_pair_le (x y : ZFSet.{0}) :
    (ZFSet.pair x y).rank ≤ succ (succ (max x.rank y.rank)) := by
  rw [ZFSet.pair, ZFSet.rank_pair, ZFSet.rank_singleton, ZFSet.rank_pair]
  exact max_le (succ_le_succ (succ_le_succ (le_max_left _ _)))
    (succ_le_succ (max_le (succ_le_succ (le_max_left _ _)) (succ_le_succ (le_max_right _ _))))

lemma rank_pair_lt_omega (x y : ZFSet.{0}) (hx : x.rank < Ordinal.omega0)
    (hy : y.rank < Ordinal.omega0) : (ZFSet.pair x y).rank < Ordinal.omega0 := by
  have hl := Ordinal.isSuccLimit_omega0
  rw [ZFSet.pair, ZFSet.rank_pair, ZFSet.rank_singleton, ZFSet.rank_pair]
  exact max_lt (hl.succ_lt (hl.succ_lt hx))
    (hl.succ_lt (max_lt (hl.succ_lt hx) (hl.succ_lt hy)))

lemma rank_natSet (n : ℕ) : (natSet n).rank = n := Ordinal.rank_toZFSet _

lemma natSet_injective : Function.Injective natSet := by
  intro a b h
  have h2 := Ordinal.toZFSet_injective h
  exact_mod_cast h2

lemma graph_le (e : ℤ → ZFSet.{0}) (he : ∀ z, (e z).rank < Ordinal.omega0) (f : ℤ → ℤ → ℤ) :
    (graph e f).rank ≤ Ordinal.omega0 := by
  refine ZFSet.rank_le_iff.2 fun y hy => ?_
  obtain ⟨p, rfl⟩ := ZFSet.mem_range.1 hy
  exact rank_pair_lt_omega _ _ (rank_pair_lt_omega _ _ (he _) (he _)) (he _)

lemma range_le (e : ℤ → ZFSet.{0}) (he : ∀ z, (e z).rank < Ordinal.omega0) :
    (ZFSet.range e).rank ≤ Ordinal.omega0 := by
  refine ZFSet.rank_le_iff.2 fun y hy => ?_
  obtain ⟨p, rfl⟩ := ZFSet.mem_range.1 hy
  exact he _

lemma record_le (e : ℤ → ZFSet.{0}) (he : ∀ z, (e z).rank < Ordinal.omega0) :
    (record e).rank ≤ succ (succ (succ (succ Ordinal.omega0))) := by
  unfold record
  exact le_trans (rank_pair_le _ _) (succ_le_succ (succ_le_succ (max_le
    ((range_le e he).trans ((le_succ _).trans (le_succ _)))
    ((rank_pair_le _ _).trans (succ_le_succ (succ_le_succ
      (max_le (graph_le e he _) (graph_le e he _))))))))

lemma usual_zero_rank : Ordinal.omega0 ≤ (usual 0).rank := by
  rw [Ordinal.omega0_le]
  intro n
  have hmem : ZFSet.pair (natSet n) (natSet n) ∈ usual 0 :=
    ZFSet.mem_range.2 ⟨⟨(n, n), by simp⟩, rfl⟩
  have h1 := ZFSet.rank_lt_of_mem hmem
  have h2 := rank_pair_left (natSet n) (natSet n)
  rw [rank_natSet] at h2
  exact ((le_succ _).trans ((le_succ _).trans h2)).trans h1.le

lemma record_usual_ge :
    succ (succ (succ (succ (succ Ordinal.omega0)))) ≤ (record usual).rank := by
  have hmem : ZFSet.pair (ZFSet.pair (usual 0) (usual 0)) (usual (0 + 0)) ∈
      graph usual (· + ·) := ZFSet.mem_range.2 ⟨(0, 0), rfl⟩
  have h1 := ZFSet.rank_lt_of_mem hmem
  have h2 := rank_pair_left (ZFSet.pair (usual 0) (usual 0)) (usual (0 + 0))
  have h3 := rank_pair_left (usual 0) (usual 0)
  have h4 : succ (succ (succ (succ Ordinal.omega0))) ≤
      (ZFSet.pair (ZFSet.pair (usual 0) (usual 0)) (usual (0 + 0))).rank :=
    le_trans (succ_le_succ (succ_le_succ
      (le_trans (succ_le_succ (succ_le_succ usual_zero_rank)) h3))) h2
  have h5 : succ (succ (succ (succ (succ Ordinal.omega0)))) ≤
      (graph usual (· + ·)).rank := succ_le_of_lt (lt_of_le_of_lt h4 h1)
  have h6 := rank_pair_left (graph usual (· + ·)) (graph usual (· * ·))
  have h7 := rank_pair_right (ZFSet.range usual)
    (ZFSet.pair (graph usual (· + ·)) (graph usual (· * ·)))
  unfold record
  exact h5.trans (((le_succ _).trans ((le_succ _).trans h6)).trans
    ((le_succ _).trans ((le_succ _).trans h7)))

lemma usual_injective : Function.Injective usual := by
  intro z w h
  have hmem : ZFSet.pair (natSet z.toNat) (natSet (-z).toNat) ∈ usual z :=
    ZFSet.mem_range.2 ⟨⟨(z.toNat, (-z).toNat), by simp⟩, rfl⟩
  rw [h] at hmem
  obtain ⟨⟨p, hp⟩, hpq⟩ := ZFSet.mem_range.1 hmem
  have h2 := ZFSet.pair_injective hpq
  have h3 := natSet_injective h2.1
  have h4 := natSet_injective h2.2
  simp only at h3 h4
  omega

end OMA.P37621

theorem OMA.solution : type_of% @OMA.S_mo_37621.main := by
  refine ⟨OMA.P37621.usual_injective, fun z => OMA.S_mo_37621.natSet (Equiv.intEquivNat z),
    fun a b h => Equiv.intEquivNat.injective (OMA.P37621.natSet_injective h), ?_⟩
  have he : ∀ z : ℤ, (OMA.S_mo_37621.natSet (Equiv.intEquivNat z)).rank < Ordinal.omega0 := by
    intro z
    rw [OMA.P37621.rank_natSet]
    exact Ordinal.natCast_lt_omega0 _
  exact lt_of_le_of_lt (OMA.P37621.record_le _ he)
    (lt_of_lt_of_le (Order.lt_succ _) OMA.P37621.record_usual_ge)
