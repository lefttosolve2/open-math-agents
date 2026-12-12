import OMAStatements.S_mo_135798
import Mathlib

/-!
Homomorphisms commute with list sums, which gives the hierarchy; a strictly positive
class pairs positively with every nonempty sum, so zero is not effective. For the
closure criterion, pick the accuracy N = |D1| + |D2| + 1: the error terms are then too
small to make an integer pairing negative. The witnesses are: two opposite classes
with the zero pairing, the classes (n, 1) for all integers n, and the empty system.
-/

open OMA.S_mo_135798 in
theorem OMA.solution : type_of% @OMA.S_mo_135798.main := by
  have hmap : ∀ (G H : AbGroup) (φ : AbHom G H) (α : Type) (f : α → G.carrier) (L : List α),
      φ.fn (listSum G f L) = listSum H (fun a => φ.fn (f a)) L := by
    intro G H φ α f L
    induction L with
    | nil => exact φ.map_zero
    | cons a rest ih =>
      show φ.fn (G.add (f a) (listSum G f rest))
        = H.add (φ.fn (f a)) (listSum H (fun a => φ.fn (f a)) rest)
      rw [φ.map_add, ih]
  have harith : ∀ (D1 D2 c1 c2 u1 u2 N m : ℤ), N = |D1| + |D2| + 1 → 1 ≤ m →
      |N * c1 - N * m * u1| ≤ m → |N * c2 - N * m * u2| ≤ m →
      0 ≤ D1 * c1 + D2 * c2 → 0 ≤ D1 * u1 + D2 * u2 := by
    intro D1 D2 c1 c2 u1 u2 N m hN hm h1 h2 hP
    by_contra hX
    have hX' : D1 * u1 + D2 * u2 ≤ -1 := by
      rw [not_le] at hX
      linarith
    have hA := abs_nonneg D1
    have hB := abs_nonneg D2
    have hNpos : 0 ≤ N := by linarith
    have hNm : 0 ≤ N * m := mul_nonneg hNpos (by linarith)
    have h3 : (N * m) * (D1 * u1 + D2 * u2) ≤ (N * m) * (-1) :=
      mul_le_mul_of_nonneg_left hX' hNm
    have h4 : |D1 * (N * c1 - N * m * u1)| ≤ |D1| * m := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h1 hA
    have h5 : |D2 * (N * c2 - N * m * u2)| ≤ |D2| * m := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h2 hB
    have h6 := le_abs_self (D1 * (N * c1 - N * m * u1))
    have h7 := le_abs_self (D2 * (N * c2 - N * m * u2))
    have h8 : 0 ≤ N * (D1 * c1 + D2 * c2) := mul_nonneg hNpos hP
    have hNm' : N * m = |D1| * m + |D2| * m + m := by
      rw [hN]
      ring
    linarith
  have hno : ∀ L : List Int, L ≠ [] →
      listSum z2Group (fun n : Int => ((n, 1) : Int × Int)) L ≠ ((0, 0) : Int × Int) := by
    have hlen : ∀ L : List Int,
        ((listSum z2Group (fun n : Int => ((n, 1) : Int × Int)) L : Int × Int)).2
          = (L.length : Int) := by
      intro L
      induction L with
      | nil => rfl
      | cons a rest ih =>
        show (1 : Int) + ((listSum z2Group (fun n : Int => ((n, 1) : Int × Int)) rest
          : Int × Int)).2 = ((rest.length + 1 : ℕ) : Int)
        rw [ih]
        push_cast
        ring
    intro L hne hL
    have h2 : ((listSum z2Group (fun n : Int => ((n, 1) : Int × Int)) L : Int × Int)).2
        = (0 : Int) := congrArg (Prod.snd : Int × Int → Int) hL
    rw [hlen] at h2
    have h3 : L.length = 0 := by exact_mod_cast h2
    exact hne (List.eq_nil_of_length_eq_zero h3)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro S
    have hRA : ZeroRatEffective S → ZeroAlgEffective S := by
      rintro ⟨L, hne, hL⟩
      refine ⟨L, hne, ?_⟩
      have h := hmap S.ratGroup S.algGroup S.ratToAlg _ S.classRat L
      rw [hL, S.ratToAlg.map_zero] at h
      exact h.symm
    have hAN : ZeroAlgEffective S → ZeroNumEffective S := by
      rintro ⟨L, hne, hL⟩
      refine ⟨L, hne, ?_⟩
      have h := hmap S.algGroup S.numGroup S.algToNum _ (classAlg S) L
      rw [hL, S.algToNum.map_zero] at h
      exact h.symm
    refine ⟨hRA, hAN, ?_⟩
    rintro ⟨D, hD⟩
    have hnn : ∀ L : List S.IrrSubvar,
        0 ≤ S.interDeg D (listSum S.numGroup (classNum S) L) := by
      intro L
      induction L with
      | nil =>
        show 0 ≤ S.interDeg D S.numGroup.zero
        rw [S.interDeg_zero]
      | cons a rest ih =>
        show 0 ≤ S.interDeg D (S.numGroup.add (classNum S a)
          (listSum S.numGroup (classNum S) rest))
        rw [S.interDeg_add]
        have h1 := hD a
        linarith
    have hnum : ¬ ZeroNumEffective S := by
      rintro ⟨L, hne, hL⟩
      cases L with
      | nil => exact hne rfl
      | cons a rest =>
        have h1 : S.interDeg D (S.numGroup.add (classNum S a)
            (listSum S.numGroup (classNum S) rest)) = S.interDeg D S.numGroup.zero :=
          congrArg (S.interDeg D) hL
        rw [S.interDeg_add, S.interDeg_zero] at h1
        have h2 := hD a
        have h3 := hnn rest
        linarith
    exact ⟨hnum, fun h => hnum (hAN h), fun h => hnum (hAN (hRA h))⟩
  · intro S
    have hsum : ∀ (D : Int × Int) (L : List S.IrrSubvar), IsNef S D →
        0 ≤ D.1 * ((listSum z2Group (classNum (toCycleSystem S)) L : Int × Int)).1
          + D.2 * ((listSum z2Group (classNum (toCycleSystem S)) L : Int × Int)).2 := by
      intro D L hnef
      induction L with
      | nil =>
        show (0 : Int) ≤ D.1 * 0 + D.2 * 0
        exact le_of_eq (by ring)
      | cons a rest ih =>
        have h1 : 0 ≤ D.1 * ((classNum (toCycleSystem S) a : Int × Int)).1
            + D.2 * ((classNum (toCycleSystem S) a : Int × Int)).2 := hnef a
        show 0 ≤ D.1 * (((classNum (toCycleSystem S) a : Int × Int)).1
              + ((listSum z2Group (classNum (toCycleSystem S)) rest : Int × Int)).1)
            + D.2 * (((classNum (toCycleSystem S) a : Int × Int)).2
              + ((listSum z2Group (classNum (toCycleSystem S)) rest : Int × Int)).2)
        linarith
    have hnonneg : ∀ (D u : Int × Int), IsNef S D → InClosedCone S u →
        0 ≤ D.1 * u.1 + D.2 * u.2 := by
      intro D u hnef hcone
      obtain ⟨L, m, _, hm, h12⟩ := hcone (D.1.natAbs + D.2.natAbs + 1) (by omega)
      have h1 : Int.natAbs (((D.1.natAbs + D.2.natAbs + 1 : ℕ) : Int)
            * ((listSum z2Group (classNum (toCycleSystem S)) L : Int × Int)).1
          - ((D.1.natAbs + D.2.natAbs + 1 : ℕ) : Int) * (m : Int) * u.1) ≤ m := h12.1
      have h2 : Int.natAbs (((D.1.natAbs + D.2.natAbs + 1 : ℕ) : Int)
            * ((listSum z2Group (classNum (toCycleSystem S)) L : Int × Int)).2
          - ((D.1.natAbs + D.2.natAbs + 1 : ℕ) : Int) * (m : Int) * u.2) ≤ m := h12.2
      have hN : ((D.1.natAbs + D.2.natAbs + 1 : ℕ) : Int) = |D.1| + |D.2| + 1 := by
        push_cast
        rfl
      refine harith D.1 D.2 _ _ u.1 u.2 _ (m : Int) hN (by exact_mod_cast hm) ?_ ?_
        (hsum D L hnef)
      · rw [← Int.natCast_natAbs]
        exact_mod_cast h1
      · rw [← Int.natCast_natAbs]
        exact_mod_cast h2
    constructor
    · exact hnonneg
    · intro u hu hc1 hc2
      constructor
      · intro D hD
        have a := hnonneg D u hD hc1
        have b : 0 ≤ D.1 * (-u.1) + D.2 * (-u.2) := hnonneg D (-u.1, -u.2) hD hc2
        show D.1 * u.1 + D.2 * u.2 = 0
        linarith
      · rintro ⟨D, _, hamp⟩
        have h1 : 0 < D.1 * u.1 + D.2 * u.2 := hamp u hu hc1
        have hne : ((-u.1, -u.2) : Int × Int) ≠ (0, 0) := by
          intro h
          exact hu (Prod.ext (neg_eq_zero.mp (Prod.mk.inj h).1) (neg_eq_zero.mp (Prod.mk.inj h).2))
        have h2 : 0 < D.1 * (-u.1) + D.2 * (-u.2) := hamp (-u.1, -u.2) hne hc2
        linarith
  · refine ⟨{ IrrSubvar := Bool
              ratGroup := z2Group
              algGroup := z2Group
              numGroup := z2Group
              classRat := fun b => cond b ((1, 0) : Int × Int) ((-1, 0) : Int × Int)
              ratToAlg := ⟨id, rfl, fun _ _ => rfl⟩
              algToNum := ⟨id, rfl, fun _ _ => rfl⟩
              DivisorClass := Unit
              interDeg := fun _ _ => 0
              interDeg_zero := fun _ => rfl
              interDeg_add := fun _ _ _ => rfl },
      ⟨true, false, Bool.noConfusion, ?_, ?_, rfl⟩,
      ⟨[true, false], List.cons_ne_nil _ _, rfl⟩,
      ⟨[true, false], List.cons_ne_nil _ _, rfl⟩,
      ⟨[true, false], List.cons_ne_nil _ _, rfl⟩, ?_⟩
    · intro h
      have h' : ((1, 0) : Int × Int) = (0, 0) := h
      exact absurd h' (by decide)
    · intro h
      have h' : ((-1, 0) : Int × Int) = (0, 0) := h
      exact absurd h' (by decide)
    · rintro ⟨D, hD⟩
      exact lt_irrefl (0 : Int) (hD true)
  · let S0 : Z2CycleSystem :=
      { IrrSubvar := Int
        ratGroup := z2Group
        algGroup := z2Group
        classRat := fun n => ((n, 1) : Int × Int)
        ratToAlg := ⟨id, rfl, fun _ _ => rfl⟩
        algToNum := ⟨id, rfl, fun _ _ => rfl⟩ }
    have hc1 : InClosedCone S0 (1, 0) := by
      intro N hN
      refine ⟨[(N : Int)], N, List.cons_ne_nil _ _, hN, ?_⟩
      show Int.natAbs ((N : Int) * ((N : Int) + 0) - (N : Int) * (N : Int) * 1) ≤ N ∧
        Int.natAbs ((N : Int) * (1 + 0) - (N : Int) * (N : Int) * 0) ≤ N
      have e1 : (N : Int) * ((N : Int) + 0) - (N : Int) * (N : Int) * 1 = 0 := by ring
      have e2 : (N : Int) * (1 + 0) - (N : Int) * (N : Int) * 0 = (N : Int) := by ring
      rw [e1, e2]
      exact ⟨Nat.zero_le N, Nat.le_refl N⟩
    have hc2 : InClosedCone S0 (-1, 0) := by
      intro N hN
      refine ⟨[-(N : Int)], N, List.cons_ne_nil _ _, hN, ?_⟩
      show Int.natAbs ((N : Int) * (-(N : Int) + 0) - (N : Int) * (N : Int) * (-1)) ≤ N ∧
        Int.natAbs ((N : Int) * (1 + 0) - (N : Int) * (N : Int) * 0) ≤ N
      have e1 : (N : Int) * (-(N : Int) + 0) - (N : Int) * (N : Int) * (-1) = 0 := by ring
      have e2 : (N : Int) * (1 + 0) - (N : Int) * (N : Int) * 0 = (N : Int) := by ring
      rw [e1, e2]
      exact ⟨Nat.zero_le N, Nat.le_refl N⟩
    refine ⟨S0, ?_, ?_, ?_, hc1, hc2, ?_⟩
    · rintro ⟨L, hne, hL⟩
      exact hno L hne hL
    · rintro ⟨L, hne, hL⟩
      exact hno L hne hL
    · rintro ⟨L, hne, hL⟩
      exact hno L hne hL
    · rintro ⟨D, _, hamp⟩
      have h1 : 0 < D.1 * 1 + D.2 * 0 := hamp (1, 0) (by decide) hc1
      have h2 : 0 < D.1 * (-1) + D.2 * 0 := hamp (-1, 0) (by decide) hc2
      linarith
  · refine ⟨{ IrrSubvar := Empty
              ratGroup := z2Group
              algGroup := z2Group
              classRat := fun e => Empty.elim e
              ratToAlg := ⟨id, rfl, fun _ _ => rfl⟩
              algToNum := ⟨id, rfl, fun _ _ => rfl⟩ },
      ⟨(1, 1), ⟨fun V => Empty.elim V, ?_⟩, fun V => Empty.elim V⟩, ?_⟩
    · intro u _ hc
      obtain ⟨L, m, hne, _⟩ := hc 1 (le_refl 1)
      cases L with
      | nil => exact absurd rfl hne
      | cons a _ => exact Empty.elim a
    · rintro ⟨L, hne, _⟩
      cases L with
      | nil => exact absurd rfl hne
      | cons a _ => exact Empty.elim a
