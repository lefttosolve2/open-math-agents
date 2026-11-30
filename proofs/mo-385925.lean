import OMAStatements.S_mo_385925

open OMA.S_mo_385925

theorem OMA.solution : type_of% @OMA.S_mo_385925.main := by
  intro k L _ _ _ h
  let D := commutators k L
  obtain ⟨s, hs⟩ := D.mkQ.exists_rightInverse_of_surjective D.range_mkQ
  have hs' (q : L ⧸ D) : D.mkQ (s q) = q := LinearMap.congr_fun hs q
  have hc (x : L) (d : L) (hd : d ∈ D) : ⁅x, d⁆ = 0 := by
    exact Submodule.span_induction (s := Set.range fun p : L × L => ⁅p.1, p.2⁆)
      (p := fun z _ => ⁅x, z⁆ = 0)
      (by rintro _ ⟨p, rfl⟩; exact h x p.1 p.2)
      (by simp)
      (by intro u v _ _ hu hv; simp [lie_add, hu, hv])
      (by intro a u _ hu; simp [lie_smul, hu]) hd
  let j : ((L ⧸ D) × D) →ₗ[k] L := s.coprod D.subtype
  have hj (p : (L ⧸ D) × D) : D.mkQ (j p) = p.1 := by
    change D.mkQ (s p.1 + (p.2 : L)) = p.1
    have hz : D.mkQ (p.2 : L) = 0 :=
      (Submodule.Quotient.mk_eq_zero (p := D)).mpr p.2.property
    rw [map_add, hs', hz, add_zero]
  have hinj : Function.Injective j := by
    intro p q hpq
    have h₁ : p.1 = q.1 := by rw [← hj, hpq, hj]
    have h₂ : (p.2 : L) = (q.2 : L) := by
      change s p.1 + (p.2 : L) = s q.1 + (q.2 : L) at hpq
      rw [h₁] at hpq
      exact add_left_cancel hpq
    exact Prod.ext h₁ (Subtype.ext h₂)
  have hsur : Function.Surjective j := by
    intro x
    have hx : x - s (D.mkQ x) ∈ D := by
      apply (Submodule.Quotient.mk_eq_zero (p := D)).mp
      change D.mkQ (x - s (D.mkQ x)) = 0
      rw [map_sub, hs', sub_self]
    refine ⟨(D.mkQ x, ⟨x - s (D.mkQ x), hx⟩), ?_⟩
    change s (D.mkQ x) + (x - s (D.mkQ x)) = x
    abel
  let e := (LinearEquiv.ofBijective j ⟨hinj, hsur⟩).symm
  have he (x : L) : j (e x) = x := e.symm_apply_apply x
  have heq (x : L) : (e x).1 = D.mkQ x := by rw [← hj, he]
  refine ⟨s, e, hs', heq, ?_⟩
  intro x y
  have hb : ⁅x, y⁆ ∈ D := Submodule.subset_span ⟨(x, y), rfl⟩
  have hb' : (e ⁅x, y⁆).1 = 0 := by simpa [heq] using hb
  refine ⟨hb', ?_⟩
  have hex (z : L) : s (D.mkQ z) + ((e z).2 : L) = z := by
    rw [← heq]
    exact he z
  have h₂ (z w : L) : ⁅((e z).2 : L), w⁆ = 0 := by
    rw [← lie_skew, hc w _ (e z).2.property, neg_zero]
  have hbr : ⁅s (D.mkQ x), s (D.mkQ y)⁆ = ⁅x, y⁆ := by
    calc
      _ = ⁅s (D.mkQ x) + ((e x).2 : L), s (D.mkQ y) + ((e y).2 : L)⁆ := by
        simp [lie_add, add_lie, h₂, hc _ _ (e y).2.property]
      _ = _ := by rw [hex, hex]
  rw [hbr]
  calc
    _ = j (e ⁅x, y⁆) := by
      change _ = s (e ⁅x, y⁆).1 + ((e ⁅x, y⁆).2 : L)
      rw [hb', map_zero, zero_add]
    _ = _ := he _
