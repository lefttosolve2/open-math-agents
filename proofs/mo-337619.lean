import OMAStatements.S_mo_337619

open OMA.S_mo_337619
open scoped BigOperators

namespace AggregateEmbedding

private noncomputable def entry {H V : Type*} [DecidableEq V]
    (a : H → Option V) (h : H) (v : V) : ℝ :=
  if a h = some v then 1 else 0

private theorem vertex_sum {H V : Type*} [Fintype H] [DecidableEq V]
    (vc : H → ℝ) (a : H → Option V) (v : V) :
    (∑ h, vc h * entry a h v) = vertexLoad vc a v := by
  unfold vertexLoad
  apply Finset.sum_congr rfl
  intro h _
  by_cases hh : a h = some v <;> simp [entry, hh]

private theorem link_sum {H V : Type*} [Fintype H] [DecidableEq V]
    (lc : H → H → ℝ) (a : H → Option V) (u v : V) :
    (∑ h, ∑ k, lc h k * (entry a h u * entry a k v)) = linkLoad lc a u v := by
  unfold linkLoad
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro k _
  by_cases h₁ : a h = some u <;> by_cases h₂ : a k = some v <;>
    simp [entry, h₁, h₂]

private theorem envelope_exact {x y z : ℝ}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    envelope x y z ↔ z = x * y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    constructor
  all_goals first
    | rintro ⟨h₀,h₁,h₂,h₃⟩; norm_num at *; linarith
    | intro h; unfold envelope; rw [h]; norm_num

private theorem row_decodes {H V : Type*} [Fintype V] [DecidableEq V]
    (x : H → V → ℝ) (hx : assignmentRows x) : ∃ a : H → Option V, x = entry a := by
  classical
  have row_unique (h : H) (u v : V) (hu : x h u = 1) (hv : x h v = 1) : u = v := by
    by_contra hn
    have hs : (∑ v ∈ ({u,v} : Finset V), x h v) ≤ ∑ v, x h v :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => by
        rcases hx.1 h v with e | e <;> simp [e])
    have hs' : (1 + 1 : ℝ) ≤ ∑ v, x h v := by simpa [hn, hu, hv] using hs
    linarith [hx.2 h]
  let a (h : H) : Option V :=
    if hv : ∃ v, x h v = 1 then some (Classical.choose hv) else none
  refine ⟨a, ?_⟩
  funext h v
  by_cases hex : ∃ u, x h u = 1
  · have hchosen := Classical.choose_spec hex
    by_cases hv : x h v = 1
    · have heq := row_unique h _ v hchosen hv
      simp [a, entry, hex, heq, hv]
    · have hne : Classical.choose hex ≠ v := fun e => hv (e ▸ hchosen)
      have hz := (hx.1 h v).resolve_right hv
      simp [a, entry, hex, hne, hz]
  · have hz := (hx.1 h v).resolve_right (fun hv => hex ⟨v,hv⟩)
    simp [a, entry, hex, hz]

private theorem linearization {H V : Type*} [Fintype H] [Fintype V] [DecidableEq V]
    (vc : H → ℝ) (lc : H → H → ℝ) (vd : V → ℝ) (ld : V → V → ℝ)
    (links : Finset (V × V)) :
    (∃ a, feasible vc lc vd ld links a) ↔
      ∃ x z, linearFeasible vc lc vd ld links x z := by
  constructor
  · rintro ⟨a, ha⟩
    have hb (h : H) (v : V) : entry a h v = 0 ∨ entry a h v = 1 := by
      by_cases hh : a h = some v <;> simp [entry, hh]
    refine ⟨entry a, (fun h k u v => entry a h u * entry a k v), ⟨hb, ?_⟩, ?_, ?_, ?_⟩
    · intro h
      cases he : a h <;> simp [entry, he, Finset.sum_ite_eq]
    · intro h k u v _
      exact (envelope_exact (hb h u) (hb k v)).2 rfl
    · intro v
      rw [vertex_sum]
      exact ha.1 v
    · intro u v huv
      rw [link_sum]
      exact ha.2 u v huv
  · rintro ⟨x, z, hx, hz, hn, he⟩
    obtain ⟨a, rfl⟩ := row_decodes x hx
    refine ⟨a, ?_, ?_⟩
    · intro v
      rw [← vertex_sum]
      exact hn v
    · intro u v huv
      rw [← link_sum]
      have hz' (h k : H) : z h k u v = entry a h u * entry a k v :=
        (envelope_exact (hx.1 h u) (hx.1 k v)).1 (hz h k u v huv)
      simpa only [hz'] using he u v huv

private theorem strictly_positive_uniform {I : Type*}
    (s : Finset I) (f : I → ℝ) (hf : ∀ i ∈ s, 0 < f i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ s, ε ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | insert i s hi ih =>
    obtain ⟨ε,hε,hmin⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    refine ⟨min (f i) ε, lt_min (hf i (Finset.mem_insert_self i s)) hε, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hmin j hj)

private theorem strict_linearization {H V : Type*} [Fintype H] [Fintype V] [DecidableEq V]
    (vc : H → ℝ) (lc : H → H → ℝ) (vd : V → ℝ) (ld : V → V → ℝ)
    (links : Finset (V × V)) :
    (∃ a, strictFeasible vc lc vd ld links a) ↔
    ∃ ε : ℝ, 0 < ε ∧ ∃ x z,
      linearFeasible vc lc (fun v => vd v + ε) (fun u v => ld u v + ε) links x z := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨en, hen, hn⟩ := strictly_positive_uniform Finset.univ
      (fun v => vertexLoad vc a v - vd v) (fun v _ => sub_pos.mpr (ha.1 v))
    obtain ⟨el, hel, hl⟩ := strictly_positive_uniform links
      (fun e => linkLoad lc a e.1 e.2 - ld e.1 e.2)
      (fun e he => sub_pos.mpr (ha.2 e.1 e.2 he))
    refine ⟨min en el, lt_min hen hel, (linearization _ _ _ _ _).mp ⟨a, ?_, ?_⟩⟩
    · intro v
      have h := (min_le_left en el).trans (hn v (Finset.mem_univ _))
      dsimp
      linarith
    · intro u v huv
      have h := (min_le_right en el).trans (hl (u,v) huv)
      dsimp at h ⊢
      linarith
  · rintro ⟨ε,hε,x,z,hxz⟩
    obtain ⟨a,ha⟩ := (linearization _ _ _ _ _).mpr ⟨x,z,hxz⟩
    refine ⟨a, ?_, ?_⟩
    · intro v
      have h := ha.1 v
      dsimp at h
      linarith
    · intro u v huv
      have h := ha.2 u v huv
      dsimp at h
      linarith

private theorem menu_bound {H V : Type*} [Fintype H] [DecidableEq V]
    (vc : H → ℝ) (lc : H → H → ℝ) (vd : V → ℝ) (ld : V → V → ℝ)
    (links : Finset (V × V)) (menu : H → Finset V) (a : H → Option V)
    (hvc : ∀ h, 0 ≤ vc h) (hlc : ∀ h k, 0 ≤ lc h k)
    (ha : ∀ h v, a h = some v → v ∈ menu h) (hf : feasible vc lc vd ld links a) :
    (∀ v, vd v ≤ vertexUpper vc menu v) ∧
    (∀ u v, (u,v) ∈ links → ld u v ≤ linkUpper lc menu u v) ∧
    (∀ S : Finset V, (∑ v ∈ S, vd v) ≤ groupUpper vc menu S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    apply (hf.1 v).trans
    apply Finset.sum_le_sum
    intro h _
    by_cases hh : a h = some v
    · simp [hh, ha _ _ hh]
    · simp only [if_neg hh]
      split
      · exact hvc h
      · rfl
  · intro u v huv
    apply (hf.2 u v huv).trans
    apply Finset.sum_le_sum
    intro h _
    apply Finset.sum_le_sum
    intro k _
    by_cases hh : a h = some u ∧ a k = some v
    · simp [hh, ha _ _ hh.1, ha _ _ hh.2]
    · simp only [if_neg hh]
      split
      · exact hlc h k
      · rfl

  · intro S
    calc
      (∑ v ∈ S, vd v) ≤ ∑ v ∈ S, vertexLoad vc a v :=
        Finset.sum_le_sum (fun v _ => hf.1 v)
      _ ≤ groupUpper vc menu S := by
        unfold vertexLoad groupUpper
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro h _
        cases hh : a h with
        | none =>
          simp only [reduceCtorEq, if_false, Finset.sum_const_zero]
          split
          · exact hvc h
          · rfl
        | some v =>
          simp only [Option.some.injEq, Finset.sum_ite_eq]
          by_cases hv : v ∈ S
          · have hm : (S ∩ menu h).Nonempty :=
              ⟨v, Finset.mem_inter.mpr ⟨hv, ha h v hh⟩⟩
            simp [hv, hm]
          · by_cases hm : (S ∩ menu h).Nonempty <;> simp [hv, hm, hvc]

private theorem cast_binLoad {H V : Type*} [Fintype H] [DecidableEq V]
    (w : H → ℕ) (a : H → Option V) (v : V) :
    (binLoad w a v : ℝ) = vertexLoad (fun h => (w h : ℝ)) a v := by
  unfold binLoad binItems vertexLoad
  rw [Nat.cast_sum, Finset.sum_filter]

private theorem sum_binLoad {H V : Type*} [Fintype H] [Fintype V] [DecidableEq V]
    (w : H → ℕ) (a : H → Option V) :
    (∑ v, binLoad w a v) = ∑ h, if a h = none then 0 else w h := by
  simp only [binLoad, binItems, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  cases a h <;> simp [Finset.sum_ite_eq]

private theorem equal_terms_of_equal_sums {I : Type*} [Fintype I]
    (f g : I → ℕ) (hle : ∀ i, f i ≤ g i) (he : ∑ i, f i = ∑ i, g i) :
    ∀ i, f i = g i := by
  intro i
  by_contra hn
  exact (ne_of_lt (Finset.sum_lt_sum (fun j _ => hle j)
    ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hle i) hn⟩)) he

private theorem bin_card_three {H : Type*} (items : Finset H) (w : H → ℕ) (B : ℕ)
    (hB : 0 < B) (hw : ∀ h, B < 4 * w h ∧ 2 * w h < B)
    (hsum : ∑ h ∈ items, w h = B) : items.card = 3 := by
  have hne : items.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at hsum
    omega
  have hupper : items.card * B < 4 * B := by
    have h := Finset.sum_lt_sum_of_nonempty hne (f := fun _ => B) (g := fun i => 4 * w i)
      (fun i _ => (hw i).1)
    rw [← Finset.mul_sum items w 4, hsum] at h
    simpa using h
  have hlower : 2 * B < items.card * B := by
    have h := Finset.sum_lt_sum_of_nonempty hne (f := fun i => 2 * w i) (g := fun _ => B)
      (fun i _ => (hw i).2)
    rw [← Finset.mul_sum items w 2, hsum] at h
    simpa using h
  have hlt := lt_of_mul_lt_mul_right hupper (Nat.zero_le _)
  have hgt := lt_of_mul_lt_mul_right hlower (Nat.zero_le _)
  omega

private theorem partition_reduction {H V : Type*} [Fintype H] [Fintype V] [DecidableEq V]
    (w : H → ℕ) (B : ℕ) (hB : 0 < B) (hW : (∑ h, w h) = Fintype.card V * B)
    (hw : ∀ h, B < 4 * w h ∧ 2 * w h < B) :
    (∃ a : H → Option V,
        feasible (fun h => (w h : ℝ)) (fun _ _ => 0) (fun _ => (B : ℝ))
          (fun _ _ => 0) ∅ a) ↔
    ∃ a : H → V, ∀ v, (binItems (some ∘ a) v).card = 3 ∧
      binLoad w (some ∘ a) v = B := by
  constructor
  · rintro ⟨a,hfa⟩
    have hl (v : V) : B ≤ binLoad w a v := by
      have hh := hfa.1 v
      rw [← cast_binLoad] at hh
      change (B : ℝ) ≤ (binLoad w a v : ℝ) at hh
      exact_mod_cast hh
    let retained (h : H) := if a h = none then 0 else w h
    have hrw (h : H) : retained h ≤ w h := by
      unfold retained
      split
      · exact Nat.zero_le _
      · rfl
    have hlo : (∑ _ : V, B) ≤ ∑ v, binLoad w a v := by
      exact Finset.sum_le_sum (fun v _ => hl v)
    have hhi : (∑ v, binLoad w a v) ≤ ∑ _ : V, B := by
      rw [sum_binLoad, show (∑ _ : V, B) = ∑ h, w h by simpa using hW.symm]
      exact Finset.sum_le_sum (fun h _ => hrw h)
    have hb := equal_terms_of_equal_sums (fun _ => B) (binLoad w a) hl (le_antisymm hlo hhi)
    have hret : (∑ h, retained h) = ∑ h, w h := by
      rw [← sum_binLoad w a, le_antisymm hhi hlo]
      simpa using hW.symm
    have he := equal_terms_of_equal_sums retained w hrw hret
    have hp (h : H) : ∃ v, a h = some v := by
      cases ha : a h with
      | none =>
        have hx := he h
        simp [retained, ha] at hx
        have := (hw h).1
        omega
      | some v => exact ⟨v, rfl⟩
    choose c hc using hp
    have hsame : (some ∘ c) = a := funext (fun h => (hc h).symm)
    refine ⟨c, ?_⟩
    intro v
    rw [hsame]
    exact ⟨bin_card_three (binItems a v) w B hB hw (hb v).symm, (hb v).symm⟩
  · rintro ⟨a,ha⟩
    refine ⟨some ∘ a, ?_, ?_⟩
    · intro v
      rw [← cast_binLoad, (ha v).2]
    · simp

end AggregateEmbedding

theorem OMA.solution : type_of% @OMA.S_mo_337619.main :=
  ⟨AggregateEmbedding.linearization, AggregateEmbedding.strict_linearization, AggregateEmbedding.menu_bound,
    AggregateEmbedding.partition_reduction⟩
