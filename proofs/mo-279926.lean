import OMAStatements.S_mo_279926

namespace OMA.Meridian
open OMA.S_mo_279926

variable {k : ℕ}
abbrev F := ZMod 2
abbrev V (k : ℕ) := Coord k → F

def red (x : Coord k → ℤ) : V k := fun j => (x j : F)

theorem span_test (e : Fin k → List (Arc k)) (m : Walk k) :
    adjustable e m ↔ red (row m) ∈ Submodule.span F
      (Set.range fun i => red (row (around (e i)))) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  have test (n : Fin k → ℤ) (j : Coord k) :
      (2 ∣ row m j + ∑ i, n i * row (around (e i)) j) ↔
      (∑ i, (n i : F) * red (row (around (e i))) j) = red (row m) j := by
    rw [← show ((2 : ℕ) : ℤ) = 2 by rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.cast_add, Int.cast_sum, add_eq_zero_iff_neg_eq, ZMod.neg_eq_self_mod_two]
    simp only [Int.cast_mul, red, eq_comm]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨fun i => (n i : F), ?_⟩
    funext j
    rw [Finset.sum_apply]
    exact (test n j).mp (hn j)
  · rintro ⟨c, hc⟩
    refine ⟨fun i => (c i).val, fun j => (test _ j).mpr ?_⟩
    have h := congrFun hc j
    rw [Finset.sum_apply] at h
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
    exact h

def trans (L : V k →ₗ[F] F) (a : Arc k) := L (red (powers a))

theorem transport (L : V k →ₗ[F] F) (w : Walk k) (b : F) :
    liftSheet (trans L) w b = b + L (red (row w)) := by
  induction w generalizing b with
  | nil =>
    have h : red (0 : Coord k → ℤ) = 0 := by funext j; simp [red]
    simp [liftSheet, row, h]
  | cons p w ih =>
    obtain ⟨a,s⟩ := p
    have h : red (row ((a,s) :: w)) = red (powers a) + red (row w) := by
      funext j
      cases s <;> simp [red, row, ZMod.neg_eq_self_mod_two]
    rw [liftSheet, ih, h, map_add, add_assoc]
    rfl

def readout (t : Arc k → F) : V k →ₗ[F] F :=
  ∑ j : Coord k, (t (j.1, if j.2 then .doublePrime else .z)) •
    (LinearMap.proj j : V k →ₗ[F] F)

theorem unit_read (t : Arc k → F) (j : Coord k) :
    readout t (red (Pi.single j 1)) = t (j.1, if j.2 then .doublePrime else .z) := by
  simp [readout, LinearMap.sum_apply, red, Pi.single_apply, mul_ite]

theorem prime_red (i : Fin k) :
    red (powers (i, Shape.prime)) =
      -(red (Pi.single (i, false) 1) + red (Pi.single (i, true) 1)) := by
  funext j
  simp [red, powers]

theorem recover (t : Arc k → F) (ht : ∀ i b, liftSheet t (triangle i) b = b) :
    trans (readout t) = t := by
  funext ⟨i,s⟩
  cases s with
  | z => exact unit_read t (i, false)
  | doublePrime => exact unit_read t (i, true)
  | prime =>
    have h := ht i 0
    simp only [triangle, around, List.map_cons, List.map_nil, liftSheet, zero_add] at h
    rw [trans, prime_red, map_neg, map_add, unit_read, unit_read]
    change -(t (i, .z) + t (i, .doublePrime)) = t (i, .prime)
    linear_combination -h

theorem triangles (L : V k →ₗ[F] F) (i : Fin k) (b : F) :
    liftSheet (trans L) (triangle i) b = b := by
  simp only [triangle, around, List.map_cons, List.map_nil, liftSheet, trans,
    prime_red, map_neg, map_add]
  simp only [powers]
  abel

end OMA.Meridian

open OMA.Meridian OMA.S_mo_279926

theorem OMA.solution : type_of% @OMA.S_mo_279926.main := by
  intro k e m
  rw [span_test]
  constructor
  · intro hm t ht b
    let L := readout t
    have he : trans L = t := recover t ht.1
    have hk : Submodule.span F (Set.range fun i => red (row (around (e i)))) ≤
        LinearMap.ker L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change L (red (row (around (e i)))) = 0
      have h := transport L (around (e i)) 0
      rw [he, ht.2, zero_add] at h
      exact h.symm
    have h := transport L m b
    rw [he, LinearMap.mem_ker.mp (hk hm), add_zero] at h
    exact h
  · intro hall
    by_contra hn
    obtain ⟨L, hL, hk⟩ := Submodule.exists_le_ker_of_notMem hn
    have hc : coversLink e (trans L) := by
      refine ⟨triangles L, fun i b => ?_⟩
      have hi : L (red (row (around (e i)))) = 0 :=
        LinearMap.mem_ker.mp (hk (Submodule.subset_span ⟨i, rfl⟩))
      rw [transport, hi, add_zero]
    have h := hall (trans L) hc 0
    rw [transport, zero_add] at h
    exact hL h
