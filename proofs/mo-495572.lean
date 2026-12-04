import OMAStatements.S_mo_495572

namespace OMA.S_mo_495572

open scoped BigOperators

variable {V : Type*} [Quiver V] [Quiver.HasInvolutiveReverse V] {k : ℕ}

lemma representative_mk_eq (p : PrimeCycle V k) :
    Quot.mk (rotationRel V k) (representative V p) = p := by
  unfold representative
  generalize_proofs h
  exact Classical.choose_spec h

lemma class_eq_of_rotation {w v : PrimeWord V k} (h : rotationRel V k w v) :
    cycleClass V w.val = cycleClass V v.val := by
  classical
  obtain ⟨j, hj⟩ := h
  apply Subtype.ext
  funext e
  change signedCount V w.val e = signedCount V v.val e
  unfold signedCount
  refine Fintype.sum_equiv (Equiv.addRight j).symm _ _ (fun i => ?_)
  rw [hj]
  change _ = (if w.val.val ((Equiv.addRight j) ((Equiv.addRight j).symm i)) = e then 1 else 0) -
      (if reverseDart V (w.val.val ((Equiv.addRight j) ((Equiv.addRight j).symm i))) = e then 1 else 0)
  rw [Equiv.apply_symm_apply]

noncomputable def classOnQuot : PrimeCycle V k → cycleGroup V :=
  Quot.lift (fun w => cycleClass V w.val) (fun _ _ h => class_eq_of_rotation h)

def inverseAut (g : GraphAut V) : GraphAut V := by
  refine ⟨(g.val.1.symm, g.val.2.symm), fun e => ?_⟩
  obtain ⟨a, b, c⟩ := g.property (g.val.2.symm e)
  rw [Equiv.apply_symm_apply] at a b c
  refine ⟨?_, ?_, ?_⟩
  · exact ((g.val.1.symm_apply_eq).mpr a).symm
  · exact ((g.val.1.symm_apply_eq).mpr b).symm
  · exact (g.val.2.symm_apply_eq).mpr c.symm

def mapPrime (g : GraphAut V) (w : PrimeWord V k) : PrimeWord V k := by
  refine ⟨mapClosed V g w.val, ?_, ?_⟩
  · intro i h
    apply w.property.1 i
    apply g.val.2.injective
    simpa only [mapClosed, (g.property _).2.2] using h
  · intro j h
    apply w.property.2 j
    intro i
    exact g.val.2.injective (h i)

def primePerm (g : GraphAut V) : Equiv.Perm (PrimeWord V k) where
  toFun := mapPrime g
  invFun := mapPrime (inverseAut g)
  left_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact g.val.2.symm_apply_apply (w.val.val i)
  right_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact g.val.2.apply_symm_apply (w.val.val i)

def movePrimePerm (f : ℕ → GraphAut V) : ℕ → Equiv.Perm (PrimeWord V k)
  | 0 => Equiv.refl _
  | n + 1 => (movePrimePerm f n).trans (primePerm (f n))

lemma movePrime_val (f : ℕ → GraphAut V) (n : ℕ) (w : PrimeWord V k) :
    (movePrimePerm f n w).val = moveWord V f n w.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change mapClosed V (f n) (movePrimePerm f n w).val =
      mapClosed V (f n) (moveWord V f n w.val)
    rw [ih]

lemma move_rotation (f : ℕ → GraphAut V) (n : ℕ) (w v : PrimeWord V k) :
    rotationRel V k w v ↔ rotationRel V k (movePrimePerm f n w) (movePrimePerm f n v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ih]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, fun i => congrArg (fun e : Dart V => (f n).val.2 e) (hj i)⟩
    · rintro ⟨j, hj⟩
      exact ⟨j, fun i => (f n).val.2.injective (hj i)⟩

def moveCyclePerm (f : ℕ → GraphAut V) (n : ℕ) : Equiv.Perm (PrimeCycle V k) :=
  Quot.congr (movePrimePerm f n) (move_rotation f n)

lemma mem_primeCycles_all [Fintype (Dart V)] (p : PrimeCycle V k) : p ∈ primeCycles V k := by
  classical
  unfold primeCycles
  exact Finset.mem_image.mpr ⟨representative V p, Finset.mem_univ _, representative_mk_eq p⟩

lemma factors_invariant [Fintype (Dart V)] {M : Type*} [CommMonoid M]
    (f : ℕ → GraphAut V) (n : ℕ) (F : cycleGroup V → M) :
    (∏ p ∈ primeCycles V k, F (cycleClass V (moveWord V f n (representative V p).val))) =
    (∏ p ∈ primeCycles V k, F (cycleClass V (representative V p).val)) := by
  refine Finset.prod_equiv (moveCyclePerm f n) (fun p => ?_) (fun p _ => ?_)
  · exact iff_of_true (mem_primeCycles_all p) (mem_primeCycles_all _)
  · apply congrArg F
    rw [← movePrime_val]
    change classOnQuot (Quot.mk (rotationRel V k) (movePrimePerm f n (representative V p))) =
      classOnQuot (Quot.mk (rotationRel V k) (representative V (moveCyclePerm f n p)))
    rw [representative_mk_eq]
    change classOnQuot (moveCyclePerm f n (Quot.mk (rotationRel V k) (representative V p))) = _
    rw [representative_mk_eq]

end OMA.S_mo_495572

open OMA.S_mo_495572
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_495572.main := by
  intro V _ _ _ _ _ _ _ ρ f n
  apply PowerSeries.ext
  intro d
  simp only [zetaAt, PowerSeries.coeff_mk]
  apply congrArg (PowerSeries.coeff d)
  apply Finset.prod_congr rfl
  intro k _
  exact factors_invariant f n (fun x => ((1 : PowerSeries ℂ) -
    PowerSeries.C (↑(ρ (Multiplicative.ofAdd x)) : ℂ) * PowerSeries.X ^ (k + 1))⁻¹)
