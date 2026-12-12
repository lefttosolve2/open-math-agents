import OMAStatements.S_mo_82173
import Mathlib.Data.List.Zip
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Group

namespace OMA.R_mo_82173_R1

open OMA.S_mo_82173

private def geodesic {A G : Type} [Group G] (gen : A → G) (w : List A) : Prop :=
  w.length = wordDist gen 1 (wordValue gen w)

private def equalEndpoints {A G : Type} [Group G] (gen : A → G) : Language (A × A) :=
  {p | wordValue gen (p.map Prod.fst) = wordValue gen (p.map Prod.snd)}

private def geodesicBigons {A G : Type} [Group G] (gen : A → G) : Language (A × A) :=
  {p | p ∈ equalEndpoints gen ∧ geodesic gen (p.map Prod.fst) ∧ geodesic gen (p.map Prod.snd)}

private theorem wordValue_append {A G : Type} [Group G] (gen : A → G) (u v : List A) :
    wordValue gen (u ++ v) = wordValue gen u * wordValue gen v := by
  simp [wordValue, List.prod_append]

private theorem inverse_word {A G : Type} [Group G] (gen : A → G)
    (hsym : ∀ a, ∃ b, gen b = (gen a)⁻¹) (w : List A) :
    ∃ w' : List A, w'.length = w.length ∧ wordValue gen w' = (wordValue gen w)⁻¹ := by
  induction w with
  | nil => exact ⟨[], rfl, by simp [wordValue]⟩
  | cons a v ih =>
    obtain ⟨v', hvlen, hvval⟩ := ih
    obtain ⟨b, hb⟩ := hsym a
    refine ⟨v' ++ [b], by simp [hvlen], ?_⟩
    rw [wordValue_append, hvval]
    simp [wordValue, hb, mul_inv_rev]

/-- Any reachable accepting continuation can be shortened to fewer than the number
of states by deleting loops, with its final state fixed. -/
private theorem short_continuation {A : Type} {σ : Type} [Fintype σ] (M : DFA A σ)
    (q : σ) (w : List A) :
    ∃ v : List A, v.length < Fintype.card σ ∧ M.evalFrom q v = M.evalFrom q w := by
  by_cases hw : w.length < Fintype.card σ
  · exact ⟨w, hw, rfl⟩
  obtain ⟨s, a, b, c, hsplit, _, hb, ha, _, hc⟩ :=
    M.evalFrom_split (s := q) (t := M.evalFrom q w) (Nat.le_of_not_lt hw) rfl
  have hshort : (a ++ c).length < w.length := by
    have hpos : 0 < b.length := List.length_pos_iff.mpr hb
    rw [hsplit]
    simp only [List.length_append]
    omega
  obtain ⟨v, hvlen, hv⟩ := short_continuation M q (a ++ c)
  exact ⟨v, hvlen, hv.trans (by rwa [M.evalFrom_of_append, ha])⟩
termination_by w.length
decreasing_by simpa only [List.length_append] using hshort

private theorem state_bound {A G σ : Type} [Group G] [Fintype σ] (gen : A → G)
    (hsym : ∀ a, ∃ b, gen b = (gen a)⁻¹) (M : DFA (A × A) σ)
    (hsound : M.accepts ≤ equalEndpoints gen) {p : List (A × A)} (hp : p ∈ M.accepts)
    (n : ℕ) : wordDist gen (wordValue gen ((p.take n).map Prod.fst))
      (wordValue gen ((p.take n).map Prod.snd)) < 2 * Fintype.card σ := by
  let q := M.evalFrom M.start (p.take n)
  obtain ⟨v, hvlen, hv⟩ := short_continuation M q (p.drop n)
  have haccept : p.take n ++ v ∈ M.accepts := by
    rw [M.mem_accepts, DFA.eval, M.evalFrom_of_append]
    change M.evalFrom q v ∈ M.accept
    rw [hv]
    change M.evalFrom (M.evalFrom M.start (p.take n)) (p.drop n) ∈ M.accept
    rw [← M.evalFrom_of_append, List.take_append_drop]
    exact M.mem_accepts.mp hp
  have heq := hsound haccept
  change wordValue gen ((p.take n ++ v).map Prod.fst) =
    wordValue gen ((p.take n ++ v).map Prod.snd) at heq
  simp only [List.map_append, wordValue_append] at heq
  obtain ⟨w, hwlen, hw⟩ := inverse_word gen hsym (v.map Prod.snd)
  have hvalue : wordValue gen (v.map Prod.fst ++ w) =
      (wordValue gen ((p.take n).map Prod.fst))⁻¹ *
        wordValue gen ((p.take n).map Prod.snd) := by
    rw [wordValue_append, hw]
    calc
      _ = (wordValue gen ((p.take n).map Prod.fst))⁻¹ *
          (wordValue gen ((p.take n).map Prod.fst) * wordValue gen (v.map Prod.fst)) *
          (wordValue gen (v.map Prod.snd))⁻¹ := by group
      _ = _ := by rw [heq]; group
  calc
    _ ≤ (v.map Prod.fst ++ w).length := by
      apply Nat.sInf_le
      exact ⟨v.map Prod.fst ++ w, rfl, hvalue⟩
    _ < _ := by
      simp only [List.length_append, List.length_map, hwlen]
      omega

/-- Find a regular language that contains every synchronous geodesic bigon and accepts
only pairs with equal endpoints. Its accepted pairs may have nongeodesic sides. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (A : Type) [Finite A] (gen : A → G) (L : Language A),
    IsAutomaticStructure gen L →
    (¬ ∃ f : Multiplicative (ℤ × ℤ) →* G, Function.Injective f) →
    ∃ R : Language (A × A), R.IsRegular ∧ geodesicBigons gen ≤ R ∧ R ≤ equalEndpoints gen

/-- Papasoglu's thin geodesic bigon criterion for a Cayley graph, stated in the
word metric. Left translation places the starting vertex at the identity. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (A : Type) [Finite A] (gen : A → G),
    (∀ a, ∃ b, gen b = (gen a)⁻¹) →
    (∀ g, ∃ w : List A, wordValue gen w = g) →
    (∃ K : ℕ, ∀ (u v : List A), geodesic gen u → geodesic gen v →
      wordValue gen u = wordValue gen v → ∀ n : ℕ,
      wordDist gen (wordValue gen (u.take n)) (wordValue gen (v.take n)) ≤ K) →
    WordHyperbolic gen

theorem main : H1 → H2 → type_of% @OMA.S_mo_82173.main := by
  intro hcover hbigon G _ A _ gen L haut hfree
  obtain ⟨R, hreg, hcontains, hsound⟩ := hcover G A gen L haut hfree
  obtain ⟨σ, hσ, M, rfl⟩ := hreg
  apply hbigon G A gen haut.1 (fun g => let ⟨w, _, hw⟩ := haut.2.2.1 g; ⟨w, hw⟩)
  refine ⟨2 * Fintype.card σ, ?_⟩
  intro u v hu hv huv n
  have hlen : u.length = v.length := by rw [hu, hv, huv]
  have hfst : (u.zip v).map Prod.fst = u := List.map_fst_zip (le_of_eq hlen)
  have hsnd : (u.zip v).map Prod.snd = v := List.map_snd_zip (le_of_eq hlen.symm)
  have hp : u.zip v ∈ M.accepts := hcontains (by
    change wordValue gen ((u.zip v).map Prod.fst) = wordValue gen ((u.zip v).map Prod.snd) ∧
      geodesic gen ((u.zip v).map Prod.fst) ∧ geodesic gen ((u.zip v).map Prod.snd)
    rw [hfst, hsnd]
    exact ⟨huv, hu, hv⟩)
  have h := state_bound gen haut.1 M hsound hp n
  simpa only [List.map_take, hfst, hsnd] using h.le

end OMA.R_mo_82173_R1
