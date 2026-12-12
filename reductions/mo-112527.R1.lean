import OMAStatements.S_mo_112527

namespace OMA.R_mo_112527_R1

open OMA.S_mo_112527

private theorem valid_swap_of_mem {t : Triple} (ht : Valid t) {s : ClassSwap}
    (hs : s ∈ [t.1, t.2.1, t.2.2]) : ValidSwap s := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact ht.1
  · exact ht.2.1
  · exact ht.2.2

private theorem nonneg_atIndex_iff (c : ResidueClass) (hc : c.1 < c.2) (k : ℤ) :
    0 ≤ atIndex c k ↔ 0 ≤ k := by
  have hm : (0 : ℤ) ≤ c.2 := by positivity
  constructor
  · intro hx
    by_contra! hk
    have hmul := mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) hm
    simp only [atIndex] at hx
    simp only [neg_one_mul] at hmul
    omega
  · intro hk
    exact add_nonneg (by positivity) (mul_nonneg hk hm)

private theorem reflected_index (c : ResidueClass) (hc : c.1 < c.2) (k : ℤ) :
    atIndex (c.2 - 1 - c.1, c.2) (-1 - k) = -1 - atIndex c k := by
  have hr : (↑(c.2 - 1 - c.1) : ℤ) + ↑c.1 + 1 = ↑c.2 := by omega
  simp only [atIndex, sub_mul, neg_one_mul]
  linarith only [hr]

private theorem reflected_valid_swap (s : ClassSwap) (hs : ValidSwap s) :
    ValidSwap ((s.1.2 - 1 - s.1.1, s.1.2), (s.2.2 - 1 - s.2.1, s.2.2)) := by
  obtain ⟨hleft, hright, hdisjoint⟩ := hs
  refine ⟨?_, ?_, ?_⟩
  · change s.1.2 - 1 - s.1.1 < s.1.2
    omega
  · change s.2.2 - 1 - s.2.1 < s.2.2
    omega
  intro k l heq
  change atIndex (s.1.2 - 1 - s.1.1, s.1.2) k =
    atIndex (s.2.2 - 1 - s.2.1, s.2.2) l at heq
  rw [show k = -1 - (-1 - k) by omega, show l = -1 - (-1 - l) by omega] at heq
  rw [reflected_index _ hleft, reflected_index _ hright] at heq
  exact hdisjoint (-1 - k) (-1 - l) (by omega)

private theorem map_orbit {t u : Triple} (f : ℤ → ℤ)
    (hstep : ∀ s ∈ [t.1, t.2.1, t.2.2], ∀ k : ℤ,
      SameOrbit u (f (atIndex s.1 k)) (f (atIndex s.2 k)))
    {x y : ℤ} (h : SameOrbit t x y) : SameOrbit u (f x) (f y) := by
  induction h with
  | rel _ _ h =>
    obtain ⟨s, hs, k, rfl, rfl⟩ := h
    exact hstep s hs k
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

private theorem reflected_orbit_iff {t u : Triple} (ht : Valid t)
    (hu : [u.1, u.2.1, u.2.2] = [t.1, t.2.1, t.2.2].map
      (fun s => ((s.1.2 - 1 - s.1.1, s.1.2), (s.2.2 - 1 - s.2.1, s.2.2))))
    (x y : ℤ) : SameOrbit t x y ↔ SameOrbit u (-1 - x) (-1 - y) := by
  constructor
  · apply map_orbit (fun z => -1 - z)
    intro s hs k
    have hv := valid_swap_of_mem ht hs
    refine .rel _ _ ⟨((s.1.2 - 1 - s.1.1, s.1.2), (s.2.2 - 1 - s.2.1, s.2.2)),
      ?_, -1 - k, ?_, ?_⟩
    · rw [hu]
      exact List.mem_map.mpr ⟨s, hs, rfl⟩
    · exact (reflected_index s.1 hv.1 k).symm
    · exact (reflected_index s.2 hv.2.1 k).symm
  · intro h
    have h' := map_orbit (t := u) (u := t) (fun z => -1 - z) (by
      intro r hr k
      rw [hu] at hr
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      have hv := valid_swap_of_mem ht hs
      refine .rel _ _ ⟨s, hs, -1 - k, ?_, ?_⟩
      · change -1 - atIndex (s.1.2 - 1 - s.1.1, s.1.2) k = _
        have hi := reflected_index s.1 hv.1 (-1 - k)
        rw [show -1 - (-1 - k) = k by omega] at hi
        omega
      · change -1 - atIndex (s.2.2 - 1 - s.2.1, s.2.2) k = _
        have hi := reflected_index s.2 hv.2.1 (-1 - k)
        rw [show -1 - (-1 - k) = k by omega] at hi
        omega) h
    simpa only [sub_sub_cancel] using h'

private theorem support_endpoints {t : Triple} {x y : ℤ} (h : SameOrbit t x y) :
    x = y ∨
      (∃ s ∈ [t.1, t.2.1, t.2.2], ∃ k : ℤ, x = atIndex s.1 k ∨ x = atIndex s.2 k) ∧
      (∃ s ∈ [t.1, t.2.1, t.2.2], ∃ k : ℤ, y = atIndex s.1 k ∨ y = atIndex s.2 k) := by
  induction h with
  | rel _ _ h =>
    obtain ⟨s, hs, k, rfl, rfl⟩ := h
    exact Or.inr ⟨⟨s, hs, k, Or.inl rfl⟩, ⟨s, hs, k, Or.inr rfl⟩⟩
  | refl => exact Or.inl rfl
  | symm _ _ _ ih => exact ih.elim (fun heq => Or.inl heq.symm) (fun hp => Or.inr hp.symm)
  | trans _ _ z _ _ ih₁ ih₂ =>
    rcases ih₁ with hxy | ⟨hx, hy⟩
    · simpa only [hxy] using ih₂
    rcases ih₂ with hyz | ⟨_, hz⟩
    · subst z
      exact Or.inr ⟨hx, hy⟩
    · exact Or.inr ⟨hx, hz⟩

private theorem left_endpoint_support {t : Triple} {s : ClassSwap} (ht : Valid t)
    (hs : s ∈ [t.1, t.2.1, t.2.2]) (k : ℤ) : InSupport t (atIndex s.1 k) :=
  ⟨atIndex s.2 k, Ne.symm ((valid_swap_of_mem ht hs).2.2 k k),
    .rel _ _ ⟨s, hs, k, rfl, rfl⟩⟩

private theorem anchor_iff {t : Triple} (ht : Valid t) :
    (∀ s ∈ [t.1, t.2.1, t.2.2], ∀ k : ℤ, 0 ≤ k →
      SameOrbit t (atIndex s.1 k) (atIndex t.1.1 0)) ↔
    (∀ x y : ℤ, 0 ≤ x → 0 ≤ y → InSupport t x → InSupport t y → SameOrbit t x y) := by
  have hmem : t.1 ∈ [t.1, t.2.1, t.2.2] := by simp
  constructor
  · intro ha
    have connect : ∀ x : ℤ, 0 ≤ x → InSupport t x → SameOrbit t x (atIndex t.1.1 0) := by
      rintro x hx ⟨y, hy, hxy⟩
      obtain ⟨s, hs, k, rfl | rfl⟩ := ((support_endpoints hxy).resolve_left (Ne.symm hy)).1
      · exact ha s hs k ((nonneg_atIndex_iff _ (valid_swap_of_mem ht hs).1 _).mp hx)
      · have hswap : SameOrbit t (atIndex s.1 k) (atIndex s.2 k) :=
          .rel _ _ ⟨s, hs, k, rfl, rfl⟩
        exact .trans _ _ _ (.symm _ _ hswap)
          (ha s hs k ((nonneg_atIndex_iff _ (valid_swap_of_mem ht hs).2.1 _).mp hx))
    intro x y hx hy hsx hsy
    exact .trans _ _ _ (connect x hx hsx) (.symm _ _ (connect y hy hsy))
  · intro h s hs k hk
    exact h _ _ ((nonneg_atIndex_iff _ (valid_swap_of_mem ht hs).1 _).mpr hk)
      ((nonneg_atIndex_iff _ ht.1.1 _).mpr (le_refl 0))
      (left_endpoint_support ht hs k) (left_endpoint_support ht hmem 0)

/-- Decide finiteness of the orbits of nonnegative integers. -/
def H1 : Prop :=
  AlgorithmicallyDecidable (fun t => ∀ x : ℤ, 0 ≤ x → {y | SameOrbit t x y}.Finite)

/-- Decide whether the first progression of each swap connects to the first residue. -/
def H2 : Prop :=
  AlgorithmicallyDecidable (fun t => ∀ s ∈ [t.1, t.2.1, t.2.2], ∀ k : ℤ,
    0 ≤ k → SameOrbit t (atIndex s.1 k) (atIndex t.1.1 0))

theorem main : H1 → H2 → type_of% @OMA.S_mo_112527.main := by
  rintro ⟨f, hcomp, hf⟩ ⟨g, hgcomp, hg⟩
  let classMap : ResidueClass → ResidueClass := fun c => (c.2 - 1 - c.1, c.2)
  let swapMap : ClassSwap → ClassSwap := fun s => (classMap s.1, classMap s.2)
  let tripleMap : Triple → Triple := fun t => (swapMap t.1, swapMap t.2.1, swapMap t.2.2)
  have hclass : Computable classMap :=
    ((Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))
      Primrec.fst).pair Primrec.snd).to_comp
  have hswap : Computable swapMap :=
    (hclass.comp Computable.fst).pair (hclass.comp Computable.snd)
  have htriple : Computable tripleMap :=
    (hswap.comp Computable.fst).pair
      ((hswap.comp (Computable.fst.comp Computable.snd)).pair
        (hswap.comp (Computable.snd.comp Computable.snd)))
  refine ⟨⟨fun t => f t && f (tripleMap t), Primrec.and.to_comp.comp hcomp
      (hcomp.comp htriple), ?_⟩, ⟨g, hgcomp, ?_⟩⟩
  · intro t ht
    have hv : Valid (tripleMap t) :=
      ⟨reflected_valid_swap t.1 ht.1, reflected_valid_swap t.2.1 ht.2.1,
        reflected_valid_swap t.2.2 ht.2.2⟩
    have horb := reflected_orbit_iff (u := tripleMap t) ht rfl
    rw [Bool.and_eq_true, hf t ht, hf (tripleMap t) hv]
    constructor
    · rintro ⟨hpos, hreflect⟩ x
      by_cases hx : 0 ≤ x
      · exact hpos x hx
      · have hfin := hreflect (-1 - x) (by omega)
        have hinj : Function.Injective (fun y : ℤ => -1 - y) := by
          intro a b hab
          change -1 - a = -1 - b at hab
          omega
        exact (hfin.preimage hinj.injOn).subset (fun y hy => (horb x y).mp hy)
    · intro h
      refine ⟨fun x _ => h x, fun x _ => ?_⟩
      have hfin := (h (-1 - x)).image (fun y : ℤ => -1 - y)
      refine hfin.subset (fun y hy => ⟨-1 - y, ?_, sub_sub_cancel _ _⟩)
      change SameOrbit (tripleMap t) x y at hy
      exact (horb (-1 - x) (-1 - y)).mpr (by simpa only [sub_sub_cancel] using hy)
  · intro t ht
    exact (hg t ht).trans (anchor_iff ht)

end OMA.R_mo_112527_R1
