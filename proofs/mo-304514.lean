import OMAStatements.S_mo_304514
import Mathlib

/-!
Write N j for the fibre size of q over j (as a complex number); it is nonzero on the image of q.
For invariant v, orbitCartan q v (q i) = N (q i) * v i, which gives existence and uniqueness of
invariant lifts. The pairing identity evalWeight b (orbitCartan q v) = sum of b (q i) * v i shows that
b o q works in part 3, and testing with indicator functions of fibres gives uniqueness.
Parts 4 and 5 follow from surjectivity via Function.surjInv.
-/

theorem OMA.solution : type_of% @OMA.S_mo_304514.main := by
  intro I J _ _ _ q hq
  have hN : ∀ i, (∑ k : I, if q k = q i then (1 : ℂ) else 0) ≠ 0 := by
    intro i
    rw [Finset.sum_boole]
    exact Nat.cast_ne_zero.mpr
      (Finset.card_ne_zero.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
  have h1 : ∀ v : I → ℂ, OMA.S_mo_304514.invariantCartan q v → ∀ i : I,
      OMA.S_mo_304514.orbitCartan q v (q i)
        = (∑ k : I, if q k = q i then (1 : ℂ) else 0) * v i := by
    intro v hv i
    show (∑ k : I, if q k = q i then v k else 0) = _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with h
    · rw [one_mul]
      exact hv k i h
    · rw [zero_mul]
  have key : ∀ (b : J → ℂ) (v : I → ℂ),
      OMA.S_mo_304514.evalWeight b (OMA.S_mo_304514.orbitCartan q v) = ∑ i, b (q i) * v i := by
    intro b v
    simp only [OMA.S_mo_304514.evalWeight, OMA.S_mo_304514.orbitCartan, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]
    exact if_pos (Finset.mem_univ _)
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · intro w
    have hinv : OMA.S_mo_304514.invariantCartan q
        (fun i => w (q i) / (∑ k : I, if q k = q i then (1 : ℂ) else 0)) := by
      intro i k h
      simp only [h]
    refine ⟨_, ⟨hinv, ?_⟩, ?_⟩
    · funext j
      obtain ⟨i, rfl⟩ := hq j
      rw [h1 _ hinv i]
      show (∑ k : I, if q k = q i then (1 : ℂ) else 0)
        * (w (q i) / (∑ k : I, if q k = q i then (1 : ℂ) else 0)) = w (q i)
      rw [mul_comm, div_mul_cancel₀ _ (hN i)]
    · rintro v ⟨hv, hvw⟩
      funext i
      have e := h1 v hv i
      rw [hvw] at e
      show v i = w (q i) / _
      rw [eq_div_iff (hN i), e, mul_comm]
  · intro b d
    refine ⟨b ∘ q, ⟨?_, ?_⟩, ?_⟩
    · intro i k h
      show b (q i) = b (q k)
      rw [h]
    · intro v _ t
      rw [key]
      rfl
    · rintro a ⟨ha, hav⟩
      funext i0
      have hv0 : OMA.S_mo_304514.invariantCartan q
          (fun i => if q i = q i0 then (1 : ℂ) else 0) := by
        intro i k h
        simp only [h]
      have e' := add_right_cancel (hav _ hv0 0)
      have L : OMA.S_mo_304514.evalWeight a (fun i => if q i = q i0 then (1 : ℂ) else 0)
          = (∑ k : I, if q k = q i0 then (1 : ℂ) else 0) * a i0 := by
        show (∑ i, a i * (if q i = q i0 then (1 : ℂ) else 0)) = _
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with h
        · rw [ha i i0 h, mul_one, one_mul]
        · rw [mul_zero, zero_mul]
      have R : (∑ i, b (q i) * (if q i = q i0 then (1 : ℂ) else 0))
          = (∑ k : I, if q k = q i0 then (1 : ℂ) else 0) * b (q i0) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with h
        · rw [h, mul_one, one_mul]
        · rw [mul_zero, zero_mul]
      exact mul_left_cancel₀ (hN i0) (L.symm.trans (e'.trans ((key b _).trans R)))
  · intro b
    constructor
    · intro h j
      obtain ⟨i, rfl⟩ := hq j
      exact h i
    · intro h i
      exact h (q i)
  · intro a ha
    constructor
    · intro hinv
      refine ⟨fun j => a (Function.surjInv hq j), ⟨fun j => ha _, ?_⟩, ?_⟩
      · funext i
        exact hinv _ _ (Function.surjInv_eq hq (q i)).symm
      · rintro b' ⟨_, hb'⟩
        funext j
        exact (congrArg b' (Function.surjInv_eq hq j)).symm.trans (congrFun hb' _).symm
    · rintro ⟨b, ⟨_, hb⟩, _⟩
      intro i k h
      rw [hb]
      show b (q i) = b (q k)
      rw [h]
