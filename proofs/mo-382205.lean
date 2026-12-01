import OMAStatements.S_mo_382205
import Mathlib

/-!
Join-irreducibles are join-prime (distributivity) and every element is the join of the
join-irreducibles below it (finiteness). Let `M` be the maximal join-irreducibles below `a` and
`lo₀` the join of the other join-irreducibles below `a`.
* `[lo, hi]` Boolean, `j < j'` join-irreducible with `j' ≤ hi` force `j ≤ lo` (take `x = lo ⊔ j`).
* `[lo₀, a]` is Boolean, and more generally `[lo, hi]` is Boolean when every join-irreducible below
  `hi` is below `lo` or in a set `T` all of whose proper join-irreducible lower bounds are below
  `lo` (relative complement `lo ⊔ ⨆ {t ∈ T | t ≰ x}`).
* (→) Every join-irreducible below a larger Boolean `[lo', hi']` would be above some `m ∈ M` and
  then force `m ≤ lo' ≤ lo₀`, impossible; so `[lo₀, a]` is maximal.
* (←) A maximal Boolean `[lo, a]` has `lo₀ ≤ lo`; a minimal join-irreducible `p` incomparable to
  all of `M` gives the Boolean interval `[lo₀, a ⊔ p]` with `T = M ∪ {p}`, so `p ≤ a`, impossible.
-/

open OMA.S_mo_382205

private def Mx {L : Type*} [Lattice L] (a m : L) : Prop :=
  SupIrred m ∧ m ≤ a ∧ ∀ j, SupIrred j → m ≤ j → j ≤ a → j = m

private lemma le_of_irr {L : Type*} [DistribLattice L] [BoundedOrder L] [Finite L] {u v : L}
    (h : ∀ j, SupIrred j → j ≤ u → j ≤ v) : u ≤ v := by
  obtain ⟨s, hs, hirr⟩ := exists_supIrred_decomposition u
  rw [← hs]
  exact Finset.sup_le fun j hj => h j (hirr hj) (hs ▸ Finset.le_sup (f := id) hj)

private lemma exists_Mx {L : Type*} [Lattice L] [Finite L] {a j : L} (hj : SupIrred j)
    (hja : j ≤ a) : ∃ m, Mx a m ∧ j ≤ m := by
  obtain ⟨b, hjb, hb⟩ :=
    (Set.toFinite {r : L | SupIrred r ∧ r ≤ a}).exists_le_maximal (show j ∈ _ from ⟨hj, hja⟩)
  exact ⟨b, ⟨hb.1.1, hb.1.2, fun y hy hby hya => le_antisymm (hb.2 ⟨hy, hya⟩ hby) hby⟩, hjb⟩

private noncomputable def lo0 {L : Type*} [Lattice L] [OrderBot L] [Finite L] (a : L) : L :=
  (Set.toFinite {j : L | SupIrred j ∧ j ≤ a ∧ ¬ Mx a j}).toFinset.sup id

private lemma K {L : Type*} [DistribLattice L] [OrderBot L] [Finite L] {a j : L}
    (hj : SupIrred j) : j ≤ lo0 a ↔ j ≤ a ∧ ¬ Mx a j := by
  constructor
  · intro h
    obtain ⟨i, hi, hji⟩ := hj.supPrime.le_finset_sup.1 h
    rw [Set.Finite.mem_toFinset] at hi
    refine ⟨hji.trans hi.2.1, fun hM => hi.2.2 ?_⟩
    have := hM.2.2 i hi.1 hji hi.2.1
    rw [this]; exact hM
  · intro h
    exact Finset.le_sup (f := id) ((Set.Finite.mem_toFinset _).2 ⟨hj, h.1, h.2⟩)

private lemma lo0_le {L : Type*} [Lattice L] [OrderBot L] [Finite L] (a : L) : lo0 a ≤ a :=
  Finset.sup_le fun i hi => ((Set.Finite.mem_toFinset _).1 hi).2.1

private lemma bool_low {L : Type*} [DistribLattice L] {lo hi j j' : L}
    (hB : BooleanInterval lo hi) (hj' : SupIrred j') (hlt : j < j') (hj'hi : j' ≤ hi) :
    j ≤ lo := by
  by_contra hjlo
  obtain ⟨y, hxy1, hxy2⟩ := hB.2 (lo ⊔ j) le_sup_left (sup_le hB.1 (hlt.le.trans hj'hi))
  have h : j' ≤ (lo ⊔ j) ⊔ y := hxy2 ▸ hj'hi
  rcases hj'.supPrime.2 h with h | h
  · rcases hj'.supPrime.2 h with h | h
    · exact hjlo (hlt.le.trans h)
    · exact absurd h (not_le_of_gt hlt)
  · exact hjlo (hxy1 ▸ le_inf le_sup_right (hlt.le.trans h))

private lemma bool_of {L : Type*} [DistribLattice L] [BoundedOrder L] [Finite L] {lo hi : L}
    (T : Set L) (hle : lo ≤ hi) (h1 : ∀ j, SupIrred j → j ≤ hi → j ≤ lo ∨ j ∈ T)
    (h2 : ∀ t ∈ T, ∀ j, SupIrred j → j ≤ t → j ≠ t → j ≤ lo) (h3 : ∀ t ∈ T, t ≤ hi) :
    BooleanInterval lo hi := by
  refine ⟨hle, fun x hx1 hx2 => ?_⟩
  let U := (Set.toFinite {t | t ∈ T ∧ ¬ t ≤ x}).toFinset
  refine ⟨lo ⊔ U.sup id, le_antisymm ?_ (le_inf hx1 le_sup_left),
    le_antisymm (sup_le hx2 (sup_le hle (Finset.sup_le fun t ht =>
      h3 t ((Set.Finite.mem_toFinset _).1 ht).1))) ?_⟩
  · apply le_of_irr
    intro j hj hjle
    have hjx : j ≤ x := hjle.trans inf_le_left
    rcases hj.supPrime.2 (hjle.trans inf_le_right) with h | h
    · exact h
    · obtain ⟨t, ht, hjt⟩ := hj.supPrime.le_finset_sup.1 h
      have ht' := (Set.Finite.mem_toFinset _).1 ht
      exact h2 t ht'.1 j hj hjt (fun e => ht'.2 (e ▸ hjx))
  · apply le_of_irr
    intro j hj hjhi
    rcases h1 j hj hjhi with h | h
    · exact le_sup_of_le_right (le_sup_of_le_left h)
    · by_cases hjx : j ≤ x
      · exact le_sup_of_le_left hjx
      · exact le_sup_of_le_right (le_sup_of_le_right
          (Finset.le_sup (f := id) ((Set.Finite.mem_toFinset _).2 ⟨h, hjx⟩)))

private lemma maxToMx {L : Type*} [Lattice L] {a : L} {q : {r : L // SupIrred r}}
    (h : Maximal (fun r : {r : L // SupIrred r} => (r : L) ≤ a) q) : Mx a q.1 :=
  ⟨q.2, h.1, fun j hj hqj hja => le_antisymm (h.2 (y := ⟨j, hj⟩) hja hqj) hqj⟩

private lemma MxToMax {L : Type*} [Lattice L] {a m : L} (hm : Mx a m) :
    Maximal (fun r : {r : L // SupIrred r} => (r : L) ≤ a) ⟨m, hm.1⟩ :=
  ⟨hm.2.1, fun y hy hmy => (show y.1 ≤ m from le_of_eq (hm.2.2 y.1 y.2 hmy hy))⟩

theorem OMA.solution : type_of% @OMA.S_mo_382205.main := by
  intro L _ _ _ a
  have hA : ∀ j, SupIrred j → j ≤ a → j ≤ lo0 a ∨ Mx a j := fun j hj hja => by
    by_cases h : Mx a j
    · exact Or.inr h
    · exact Or.inl ((K hj).2 ⟨hja, h⟩)
  have hMlow : ∀ t, Mx a t → ∀ j, SupIrred j → j ≤ t → j ≠ t → j ≤ lo0 a :=
    fun t ht j hj hjt hne => (K hj).2 ⟨hjt.trans ht.2.1, fun hjM => hne (hjM.2.2 t ht.1 hjt ht.2.1).symm⟩
  have hB0 : BooleanInterval (lo0 a) a :=
    bool_of {m | Mx a m} (lo0_le a) (fun j hj hja => hA j hj hja) hMlow (fun t ht => ht.2.1)
  constructor
  · intro hL
    refine ⟨lo0 a, hB0, fun lo' hi' hB' hlo' hhi' => ?_⟩
    have hM : ∀ m, Mx a m → ¬ m ≤ lo' := fun m hm hle => ((K hm.1).1 (hle.trans hlo')).2 hm
    refine ⟨le_antisymm hlo' (le_of_irr fun j hj hjlo => ?_), le_antisymm (le_of_irr fun j hj hjhi => ?_) hhi'⟩
    · obtain ⟨hja, hnM⟩ := (K hj).1 hjlo
      obtain ⟨m, hm, hjm⟩ := exists_Mx hj hja
      have hne : j ≠ m := fun e => hnM (e ▸ hm)
      exact bool_low hB' hm.1 (lt_of_le_of_ne hjm hne) (hm.2.1.trans hhi')
    · obtain ⟨q, hq, hcmp⟩ := hL ⟨j, hj⟩
      have hqM := maxToMx hq
      rcases hcmp with h | h
      · exact (show j ≤ q.1 from h).trans hqM.2.1
      · have h' : q.1 ≤ j := h
        by_cases e : q.1 = j
        · exact e ▸ hqM.2.1
        · exact absurd (bool_low hB' hj (lt_of_le_of_ne h' e) hjhi) (hM _ hqM)
  · rintro ⟨lo, hB, hmax⟩ ⟨p0, hp0⟩
    by_contra hcon
    have hp0B : p0 ∈ {r : L | SupIrred r ∧ ∀ m, Mx a m → ¬ r ≤ m ∧ ¬ m ≤ r} := by
      refine ⟨hp0, fun m hm => ?_⟩
      constructor
      · intro hle; exact hcon ⟨⟨m, hm.1⟩, MxToMax hm, Or.inl hle⟩
      · intro hle; exact hcon ⟨⟨m, hm.1⟩, MxToMax hm, Or.inr hle⟩
    obtain ⟨p, -, hpmin⟩ := (Set.toFinite _).exists_le_minimal hp0B
    have hpB := hpmin.1
    have hlo : lo0 a ≤ lo := le_of_irr fun j hj hjlo => by
      obtain ⟨hja, hnM⟩ := (K hj).1 hjlo
      obtain ⟨m, hm, hjm⟩ := exists_Mx hj hja
      have hne : j ≠ m := fun e => hnM (e ▸ hm)
      exact bool_low hB hm.1 (lt_of_le_of_ne hjm hne) hm.2.1
    have hbelow : ∀ j, SupIrred j → j < p → j ≤ a := by
      intro j hj hjp
      by_contra hja
      have hjB : j ∈ {r : L | SupIrred r ∧ ∀ m, Mx a m → ¬ r ≤ m ∧ ¬ m ≤ r} := by
        refine ⟨hj, fun m hm => ⟨fun hle => hja (hle.trans hm.2.1), fun hle => ?_⟩⟩
        exact (hpB.2 m hm).2 (hle.trans hjp.le)
      exact absurd (hpmin.2 hjB hjp.le) (not_le_of_gt hjp)
    have hBp : BooleanInterval (lo0 a) (a ⊔ p) := by
      refine bool_of ({m | Mx a m} ∪ {p}) ((lo0_le a).trans le_sup_left) ?_ ?_ ?_
      · intro j hj hjle
        by_cases e : j = p
        · exact Or.inr (Or.inr e)
        · have hja : j ≤ a := by
            rcases hj.supPrime.2 hjle with h | h
            · exact h
            · exact hbelow j hj (lt_of_le_of_ne h e)
          rcases hA j hj hja with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
      · intro t ht j hj hjt hne
        rcases ht with ht | ht
        · exact hMlow t ht j hj hjt hne
        · rw [Set.mem_singleton_iff] at ht
          subst ht
          exact (K hj).2 ⟨hbelow j hj (lt_of_le_of_ne hjt hne), fun hjM => (hpB.2 j hjM).2 hjt⟩
      · intro t ht
        rcases ht with ht | ht
        · exact le_sup_of_le_left ht.2.1
        · rw [Set.mem_singleton_iff] at ht
          rw [ht]
          exact le_sup_right
    obtain ⟨-, hap⟩ := hmax (lo0 a) (a ⊔ p) hBp hlo le_sup_left
    have hpa : p ≤ a := sup_eq_left.1 hap
    obtain ⟨m, hm, hpm⟩ := exists_Mx hpB.1 hpa
    exact (hpB.2 m hm).1 hpm
