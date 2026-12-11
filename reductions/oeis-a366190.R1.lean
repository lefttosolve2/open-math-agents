import OMAStatements.S_oeis_a366190
import Mathlib

/-!
The checkerboard coloring forces every lattice polygon to have even length.
Translation places a polygon of length `m` in the box `[-m,m]^3`, with its
initial vertex at the origin. Thus minimality can be certified against finite
arrays of bounded coordinates of even length. The two remaining hypotheses
cover the lengths listed in A366190 from 40 to 64 and the lengths beyond them.
-/

namespace OMA.R_oeis_a366190_R1

open OMA.S_oeis_a366190 Set
open scoped BigOperators

private abbrev Box (m : ℕ) := Fin m → Fin 3 → Fin (2 * m + 1)

private def decode {m : ℕ} (v : Box m) : Fin m → LatticePoint :=
  fun j a => (v j a).val - (m : ℤ)

private theorem coordinate_step_le {m : ℕ} {w : Fin m → LatticePoint}
    (hw : LatticePolygon w) (j : Fin m) (a : Fin 3) :
    (w (nextIndex j) a - w j a).natAbs ≤ 1 := by
  rw [← hw.2.2 j]
  exact Finset.single_le_sum (f := fun b => (w (nextIndex j) b - w j b).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)

private theorem coordinate_bounds {m : ℕ} {w : Fin m → LatticePoint}
    (hw : LatticePolygon w) (o : Fin m) (ho : o.val = 0) (a : Fin 3) :
    ∀ (k : ℕ) (hk : k < m), -(k : ℤ) ≤ w ⟨k, hk⟩ a - w o a ∧
      w ⟨k, hk⟩ a - w o a ≤ k := by
  intro k
  induction k with
  | zero =>
    intro hk
    have he : (⟨0, hk⟩ : Fin m) = o := Fin.ext ho.symm
    simp [he]
  | succ k ih =>
    intro hk
    let j : Fin m := ⟨k, by omega⟩
    have hnext : nextIndex j = ⟨k + 1, hk⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hk)
    have h := coordinate_step_le hw j a
    rw [hnext] at h
    obtain ⟨hlo, hhi⟩ := ih j.isLt
    change -(k : ℤ) ≤ w j a - w o a at hlo
    change w j a - w o a ≤ (k : ℤ) at hhi
    omega

private theorem parity_of_latticePolygon {m : ℕ} {w : Fin m → LatticePoint}
    (hw : LatticePolygon w) : Even m := by
  let col (j : Fin m) := ∑ a : Fin 3, (w j a : ZMod 2)
  have hrotate (j : Fin m) : nextIndex j = finRotate m j := by
    let _ : NeZero m := j.neZero
    rw [finRotate_apply]
    apply Fin.ext
    change (j.val + 1) % m = (j.val + (1 : Fin m).val) % m
    rw [Fin.val_one', Nat.add_mod_mod]
  have hcol (j : Fin m) : col (nextIndex j) - col j = 1 := by
    have cast_abs (d : ℤ) : (d.natAbs : ZMod 2) = (d : ZMod 2) := by
      rcases Int.natAbs_eq d with h | h
      · simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ZMod 2)) h.symm
      · simpa only [Int.cast_neg, Int.cast_natCast, CharTwo.neg_eq] using
          congrArg (fun z : ℤ => (z : ZMod 2)) h.symm
    have hj := congrArg (fun k : ℕ => (k : ZMod 2)) (hw.2.2 j)
    simpa only [Nat.cast_sum, Nat.cast_one, cast_abs, Int.cast_sub, col, Finset.sum_sub_distrib]
      using hj
  apply ZMod.natCast_eq_zero_iff_even.mp
  have hz : (∑ j : Fin m, (col (nextIndex j) - col j)) = 0 := by
    rw [Finset.sum_sub_distrib]
    simp only [hrotate]
    rw [Equiv.sum_comp (finRotate m) col, sub_self]
  simpa only [hcol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one] using hz

private theorem translated_polygon {m : ℕ} {w : Fin m → LatticePoint}
    (hw : LatticePolygon w) (c : LatticePoint) : LatticePolygon (fun j => w j + c) := by
  refine ⟨hw.1, fun j k h => hw.2.1 (add_right_cancel h), fun j => ?_⟩
  simpa only [Pi.add_apply, add_sub_add_right_eq_sub] using hw.2.2 j

private theorem translate_curve {m : ℕ} (w : Fin m → Point) (c : Point) :
    (fun x => c + x) '' curve w = curve (fun j => c + w j) := by
  simp only [curve, edge, image_iUnion, segment_translate_image]

private theorem translate_isotopy (K : Set Point) (c : Point) :
    AmbientIsotopic K ((fun x => c + x) '' K) := by
  refine ⟨fun t => Homeomorph.addLeft ((t : ℝ) • c), ?_, ?_, ?_, ?_⟩
  · exact (continuous_subtype_val.comp continuous_fst).smul continuous_const |>.add continuous_snd
  · change Continuous (fun z : Time × Point => -((z.1 : ℝ) • c) + z.2)
    exact ((continuous_subtype_val.comp continuous_fst).smul continuous_const).neg.add continuous_snd
  · ext x a
    simp
  · simp

private theorem isotopy_trans {K L J : Set Point} (hKL : AmbientIsotopic K L)
    (hLJ : AmbientIsotopic L J) : AmbientIsotopic K J := by
  obtain ⟨A, hA, hAi, hA0, hA1⟩ := hKL
  obtain ⟨B, hB, hBi, hB0, hB1⟩ := hLJ
  refine ⟨fun t => (A t).trans (B t), ?_, ?_, ?_, ?_⟩
  · exact hB.comp (continuous_fst.prodMk hA)
  · exact hAi.comp (continuous_fst.prodMk hBi)
  · change (A ⟨0, by simp⟩).trans (B ⟨0, by simp⟩) = Homeomorph.refl Point
    rw [hA0, hB0]
    rfl
  · change ((B ⟨1, by simp⟩) ∘ (A ⟨1, by simp⟩)) '' K = J
    rw [image_comp, hA1, hB1]

private theorem normalize {m : ℕ} {w : Fin m → LatticePoint} (hw : LatticePolygon w) :
    ∃ v : Box m, LatticePolygon (decode v) ∧ (∀ h0 : 0 < m, decode v ⟨0, h0⟩ = 0) ∧
      AmbientIsotopic (latticeCurve w) (latticeCurve (decode v)) := by
  let o : Fin m := ⟨0, by have := hw.1; omega⟩
  let c : LatticePoint := -w o
  have hb (j : Fin m) (a : Fin 3) :
      0 ≤ (m : ℤ) + (w j + c) a ∧ (m : ℤ) + (w j + c) a ≤ 2 * (m : ℤ) := by
    obtain ⟨hlo, hhi⟩ := coordinate_bounds hw o rfl a j.val j.isLt
    change -(j.val : ℤ) ≤ w j a - w o a at hlo
    change w j a - w o a ≤ (j.val : ℤ) at hhi
    change 0 ≤ (m : ℤ) + (w j a + -w o a) ∧ _
    simp only [Pi.add_apply, Pi.neg_apply, c]
    omega
  let v : Box m := fun j a => ⟨((m : ℤ) + (w j + c) a).toNat, by
    have h := (hb j a).2
    omega⟩
  have hv : decode v = fun j => w j + c := by
    funext j a
    simp only [decode, v, Int.toNat_of_nonneg (hb j a).1, add_sub_cancel_left]
  refine ⟨v, hv ▸ translated_polygon hw c, ?_, ?_⟩
  · intro h0
    rw [hv]
    change w o + -w o = 0
    exact add_neg_cancel _
  · let shift : Point := fun a => (c a : ℝ)
    have h := translate_isotopy (latticeCurve w) shift
    rw [latticeCurve, translate_curve] at h
    have hcurve : curve (fun j => shift + fun a => (w j a : ℝ)) = latticeCurve (decode v) := by
      rw [latticeCurve, hv]
      congr 1
      funext j a
      simp [shift, add_comm]
    rw [hcurve] at h
    exact h

private def FiniteCertificate (n : ℕ) : Prop :=
  ∃ v : Box n, LatticePolygon (decode v) ∧ IsPrimeKnot (latticeCurve (decode v)) ∧
    ∀ m : ℕ, 4 ≤ m → m + 2 ≤ n → Even m → ∀ w : Box m,
      LatticePolygon (decode w) → (∀ h0 : 0 < m, decode w ⟨0, h0⟩ = 0) →
      ¬ AmbientIsotopic (latticeCurve (decode v)) (latticeCurve (decode w))

/-- Supply finite box certificates for the even lengths through the latest
listed term of A366190. -/
def H1 : Prop := ∀ n : ℕ, 40 ≤ n → n ≤ 64 → Even n → FiniteCertificate n

/-- Supply finite box certificates uniformly for all subsequent even lengths. -/
def H2 : Prop := ∀ n : ℕ, 64 < n → Even n → FiniteCertificate n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a366190.main := by
  intro hbase hlarge n hn he
  have hc : FiniteCertificate n := by
    by_cases h : n ≤ 64
    · exact hbase n hn h he
    · exact hlarge n (lt_of_not_ge h) he
  obtain ⟨v, hv, hprime, hmin⟩ := hc
  refine ⟨decode v, hv, hprime, fun m w hw hiso => ?_⟩
  by_contra! hsmall
  have hem := parity_of_latticePolygon hw
  have hgap : m + 2 ≤ n := by
    obtain ⟨k, hk⟩ := he
    obtain ⟨l, hl⟩ := hem
    omega
  obtain ⟨u, hu, h0, hi⟩ := normalize hw
  exact hmin m hw.1 hgap hem u hu h0 (isotopy_trans hiso hi)

end OMA.R_oeis_a366190_R1
