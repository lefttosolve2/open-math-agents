import OMAStatements.S_mo_279926

/- Crux: ∀ (k : ℕ) (v : Fin k → Coord k → ZMod 2) (x : Coord k → ZMod 2),
    x ∉ Submodule.span (ZMod 2) (Set.range v) →
      ∃ f : (Coord k → ZMod 2) →ₗ[ZMod 2] ZMod 2,
        (∀ i : Fin k, f (v i) = 0) ∧ f x = 1. -/

open OMA.S_mo_279926

private lemma parity_separation (k : ℕ) (v : Fin k → Coord k → ZMod 2)
    (x : Coord k → ZMod 2) (hx : x ∉ Submodule.span (ZMod 2) (Set.range v)) :
    ∃ f : (Coord k → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      (∀ i : Fin k, f (v i) = 0) ∧ f x = 1 := by
  let W := Submodule.span (ZMod 2) (Set.range v)
  have hq : W.mkQ x ≠ 0 := by
    intro h
    exact hx ((Submodule.Quotient.mk_eq_zero W).mp h)
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hq
  refine ⟨g.comp W.mkQ, ?_, hg⟩
  intro i
  have hi : W.mkQ (v i) = 0 :=
    (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span (Set.mem_range_self i))
  simp [hi]

variable {k : ℕ}

private def rowParity (w : Walk k) : Coord k → ZMod 2 :=
  fun j => (row w j : ZMod 2)

private def arcParity (a : Arc k) : Coord k → ZMod 2 :=
  fun j => (powers a j : ZMod 2)

private lemma rowParity_nil : rowParity ([] : Walk k) = 0 := by
  funext j
  simp [rowParity, row]

private lemma rowParity_cons (a : Arc k) (s : Bool) (w : Walk k) :
    rowParity ((a, s) :: w) = arcParity a + rowParity w := by
  funext j
  cases s <;> simp [rowParity, row, arcParity, CharTwo.neg_eq]

private lemma cast_single (i j : Coord k) :
    (↑((Pi.single i 1 : Coord k → ℤ) j) : ZMod 2) =
      (Pi.single i 1 : Coord k → ZMod 2) j := by
  by_cases h : j = i <;> simp [Pi.single_apply, h]

private lemma arcParity_eq (i : Fin k) (s : Shape) :
    arcParity (i, s) = match s with
      | .z => Pi.single (i, false) 1
      | .prime => Pi.single (i, false) 1 + Pi.single (i, true) 1
      | .doublePrime => Pi.single (i, true) 1 := by
  funext j
  cases s <;> simp only [arcParity, powers, Pi.neg_apply, Pi.add_apply, Int.cast_neg,
    Int.cast_add, CharTwo.neg_eq, cast_single]

private lemma triangle_parity (i : Fin k) : rowParity (triangle i) = 0 := by
  funext j
  simp only [triangle, around, List.map_cons, List.map_nil, rowParity_cons, rowParity_nil,
    add_zero, arcParity_eq, Pi.add_apply, Pi.zero_apply, add_assoc, CharTwo.add_self_eq_zero]

private lemma lift_parity (f : (Coord k → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (w : Walk k) (b : ZMod 2) :
    liftSheet (fun a => f (arcParity a)) w b = b + f (rowParity w) := by
  induction w generalizing b with
  | nil => simp [liftSheet, rowParity_nil]
  | cons p w ih =>
    rcases p with ⟨a, s⟩
    rw [liftSheet, ih, rowParity_cons, map_add, add_assoc]

private lemma functional_of_triangles (t : Arc k → ZMod 2)
    (ht : ∀ (i : Fin k) (b : ZMod 2), liftSheet t (triangle i) b = b) :
    ∃ f : (Coord k → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      t = fun a => f (arcParity a) := by
  let f : (Coord k → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    ∑ j : Coord k, t (j.1, if j.2 then .doublePrime else .z) • LinearMap.proj j
  have hsingle (j : Coord k) :
      f (Pi.single j 1) = t (j.1, if j.2 then .doublePrime else .z) := by
    simp [f, LinearMap.sum_apply, Pi.single_apply, mul_ite]
  have hp (i : Fin k) : t (i, .prime) = t (i, .z) + t (i, .doublePrime) := by
    have hs : t (i, .z) + t (i, .prime) + t (i, .doublePrime) = 0 := by
      simpa [triangle, around, liftSheet] using ht i 0
    have h : t (i, .prime) + (t (i, .z) + t (i, .doublePrime)) = 0 := by
      rwa [← add_assoc, add_comm (t (i, .prime)) (t (i, .z))]
    simpa only [add_eq_zero_iff_eq_neg, CharTwo.neg_eq] using h
  refine ⟨f, ?_⟩
  funext a
  rcases a with ⟨i, s⟩
  cases s <;> simp [arcParity_eq, hsingle, hp]

private lemma adjustable_iff_span (edges : Fin k → List (Arc k)) (m : Walk k) :
    adjustable edges m ↔
      rowParity m ∈ Submodule.span (ZMod 2) (Set.range fun i => rowParity (around (edges i))) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  have hpar (n : Fin k → ℤ) (j : Coord k) :
      2 ∣ row m j + ∑ i, n i * row (around (edges i)) j ↔
        (∑ i, (n i : ZMod 2) * rowParity (around (edges i)) j) = rowParity m j := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).symm.trans ?_
    push_cast
    change rowParity m j + _ = 0 ↔ _
    rw [add_comm, add_eq_zero_iff_eq_neg, CharTwo.neg_eq]
    rfl
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨fun i => (n i : ZMod 2), ?_⟩
    funext j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (hpar n j).mp (hn j)
  · rintro ⟨c, hc⟩
    let n : Fin k → ℤ := fun i => ((c i).val : ℤ)
    refine ⟨n, fun j => (hpar n j).mpr ?_⟩
    simpa only [n, Int.cast_natCast, ZMod.natCast_zmod_val, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using congrFun hc j

theorem OMA.solution : type_of% @OMA.S_mo_279926.main := by
  intro k edges m
  rw [adjustable_iff_span]
  constructor
  · intro hm t ht b
    obtain ⟨f, rfl⟩ := functional_of_triangles t ht.1
    have hker : Submodule.span (ZMod 2) (Set.range fun i => rowParity (around (edges i))) ≤
        LinearMap.ker f := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      apply LinearMap.mem_ker.mpr
      simpa only [lift_parity, zero_add] using ht.2 i 0
    rw [lift_parity, LinearMap.mem_ker.mp (hker hm), add_zero]
  · intro hm
    by_contra hx
    obtain ⟨f, hedge, hfx⟩ := parity_separation k (fun i => rowParity (around (edges i))) _ hx
    let t : Arc k → ZMod 2 := fun a => f (arcParity a)
    have ht : coversLink edges t := by
      constructor
      · intro i b
        simp [t, lift_parity, triangle_parity]
      · intro i b
        simp [t, lift_parity, hedge]
    have he : f (rowParity m) = 0 := by
      simpa only [t, lift_parity, zero_add] using hm t ht 0
    exact one_ne_zero (hfx.symm.trans he)

