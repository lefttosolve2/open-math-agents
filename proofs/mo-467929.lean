import OMAStatements.S_mo_467929
import Mathlib

-- Credit: @deepqntm

open OMA.S_mo_467929

private abbrev Fits {n : ℕ} (A : Vertex n → Vertex n → Vertex n → Bool)
    (i : Vertex n) (t : EdgePos n → Mask n) (p : Lab n) :=
  ∀ e, i ∈ (t e).val ↔ entry A i p e = true

private abbrev Preserves {n : ℕ} (A : Vertex n → Vertex n → Vertex n → Bool)
    (i : Vertex n) (g : Lab n) := ∀ x y, A i (g x) (g y) = A i x y

-- The mask at each ordered vertex pair is uniquely determined by the labellings.
private def forgetMasks {n : ℕ} (A : Vertex n → Vertex n → Vertex n → Bool)
    (v : Fiberwise A) : Coherent A := by
  refine ⟨fun i => (v.2 i).val, fun e => ?_⟩
  have he : column A (fun i => (v.2 i).val) e = (v.1 e).val := by
    ext i
    simpa [column] using ((v.2 i).property e).symm
  rw [he]
  exact (v.1 e).property

private noncomputable def groupByMasks {n : ℕ} (A : Vertex n → Vertex n → Vertex n → Bool) :
    Coherent A ≃ Fiberwise A := by
  apply Equiv.symm
  apply Equiv.ofBijective (forgetMasks A)
  constructor
  · rintro ⟨t, u⟩ ⟨s, v⟩ h
    have hu (i : Vertex n) : (u i).val = (v i).val :=
      congrFun (congrArg Subtype.val h) i
    have ht : t = s := by
      funext e
      apply Subtype.ext
      ext i
      rw [(u i).property e, (v i).property e, hu i]
    subst s
    congr 1
    funext i
    exact Subtype.ext (hu i)
  · intro u
    refine ⟨⟨fun e => ⟨column A u.val e, u.property e⟩, fun i => ⟨u.val i, ?_⟩⟩, rfl⟩
    intro e
    simp [column]

-- Once a labelling in the fibre is fixed, every other one differs by a unique automorphism.
private def matchesFromAut {n : ℕ} (A : Vertex n → Vertex n → Vertex n → Bool)
    (i : Vertex n) (t : EdgePos n → Mask n) (p : Lab n) (hp : Fits A i t p) :
    {g : Lab n // Preserves A i g} ≃ {q : Lab n // Fits A i t q} where
  toFun g := ⟨p.trans g.val, fun e => by
    change _ ↔ A i (g.val (p e.1)) (g.val (p e.2)) = true
    rw [g.property]
    exact hp e⟩
  invFun q := ⟨p.symm.trans q.val, fun x y => by
    let e : EdgePos n := (p.symm x, p.symm y)
    have h : entry A i q.val e = entry A i p e :=
      Bool.eq_iff_iff.mpr ((q.property e).symm.trans (hp e))
    simpa [e, entry] using h⟩
  left_inv g := by
    apply Subtype.ext
    ext x
    simp
  right_inv q := by
    apply Subtype.ext
    ext x
    simp

theorem OMA.solution : type_of% @OMA.S_mo_467929.main := by
  classical
  intro n _ A
  let e := groupByMasks A
  have total : countCoherent A =
      ∑ t : EdgePos n → Mask n, ∏ i : Vertex n, matchCard A i t := by
    calc
      countCoherent A = Fintype.card (Coherent A) := (Fintype.card_subtype _).symm
      _ = Fintype.card (Fiberwise A) := Fintype.card_congr e
      _ = _ := by simp only [Fiberwise, Fintype.card_sigma, Fintype.card_pi,
        Fintype.card_subtype, matchCard]
  refine ⟨⟨e⟩, total, ?_⟩
  rw [total]
  apply Finset.dvd_sum
  intro t _
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  by_cases h : ∃ p, Fits A i t p
  · obtain ⟨p, hp⟩ := h
    have hc := Fintype.card_congr (matchesFromAut A i t p hp)
    simpa only [Fintype.card_subtype, automs, matchCard, Fits, Preserves] using dvd_of_eq hc
  · have hempty : (Finset.univ.filter (Fits A i t)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      simpa using not_exists.mp h
    change automs A i ∣ (Finset.univ.filter (Fits A i t)).card
    rw [hempty, Finset.card_empty]
    exact dvd_zero _

