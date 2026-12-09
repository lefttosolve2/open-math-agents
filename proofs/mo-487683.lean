import OMAStatements.S_mo_487683
import Mathlib

open OMA.S_mo_487683

namespace OMA.Aux487683

def pi (i j : Fin 8) : Fin 8 := (unitMul i j).2

def sg (i j : Fin 8) : Bool := (unitMul i j).1

/-- Basis of the sign-pattern space, as rows indexed by `Fin 4`. -/
def bas : Fin 4 → Fin 8 → Bool :=
  ![![false, false, false, true, true, false, true, true],
    ![false, false, true, false, true, true, true, false],
    ![false, true, false, false, false, true, true, true],
    ![true, false, false, false, true, true, false, true]]

def ssum (a : Fin 4 → Bool) (j : Fin 8) : Bool :=
  xor (xor (xor (a 0 && bas 0 j) (a 1 && bas 1 j)) (a 2 && bas 2 j)) (a 3 && bas 3 j)

lemma pi_comp : ∀ i k : Fin 8, ∃ m : Fin 8, ∀ j : Fin 8, pi i (pi k j) = pi m j := by
  decide

lemma pi_inv : ∀ i j : Fin 8, pi i (pi i j) = j := by decide

lemma pi_seven : ∀ j : Fin 8, pi 7 j = j := by decide

lemma pi_apply_seven : ∀ i : Fin 8, pi i 7 = i := by decide

lemma ssum_xor : ∀ a b : Fin 4 → Bool, ∃ c : Fin 4 → Bool,
    ∀ j : Fin 8, ssum c j = xor (ssum a j) (ssum b j) := by decide

lemma ssum_pull : ∀ (a : Fin 4 → Bool) (k : Fin 8), ∃ c : Fin 4 → Bool,
    ∀ j : Fin 8, ssum c j = ssum a (pi k j) := by decide

lemma sg_pull : ∀ i : Fin 8, ∃ a : Fin 4 → Bool,
    ∀ j : Fin 8, ssum a j = sg i (pi i j) := by decide

lemma gen_pat : ∀ (c : Bool) (i : Fin 8), ∃ a : Fin 4 → Bool,
    ∀ j : Fin 8, ssum a j = xor c (sg i j) := by decide

lemma ssum_inj : ∀ a b : Fin 4 → Bool, (∀ j : Fin 8, ssum a j = ssum b j) → a = b := by
  decide

/-- The permutation `(b, j) ↦ (b ⊕ s(j), πᵢ(j))`; `πᵢ` is an involution, so the
inverse has the same index map `πᵢ` with the sign pattern pulled back along `πᵢ`. -/
def permOf (ia : Fin 8 × (Fin 4 → Bool)) : Equiv.Perm (Bool × Fin 8) where
  toFun p := (xor p.1 (ssum ia.2 p.2), pi ia.1 p.2)
  invFun p := (xor p.1 (ssum ia.2 (pi ia.1 p.2)), pi ia.1 p.2)
  left_inv := by
    rintro ⟨b, j⟩
    show (xor (xor b (ssum ia.2 j)) (ssum ia.2 (pi ia.1 (pi ia.1 j))), pi ia.1 (pi ia.1 j)) =
      (b, j)
    rw [pi_inv ia.1 j]
    cases b <;> cases hX : ssum ia.2 j <;> rfl
  right_inv := by
    rintro ⟨b, j⟩
    show (xor (xor b (ssum ia.2 (pi ia.1 j))) (ssum ia.2 (pi ia.1 j)), pi ia.1 (pi ia.1 j)) =
      (b, j)
    rw [pi_inv ia.1 j]
    cases b <;> cases hX : ssum ia.2 (pi ia.1 j) <;> rfl

lemma permOf_apply (ia : Fin 8 × (Fin 4 → Bool)) (p : Bool × Fin 8) :
    permOf ia p = (xor p.1 (ssum ia.2 p.2), pi ia.1 p.2) := rfl

lemma permOf_inj : Function.Injective permOf := by
  rintro ⟨i, a⟩ ⟨k, b⟩ h
  have h1 : ∀ j : Fin 8, pi i j = pi k j := by
    intro j
    have hj := Equiv.ext_iff.mp h (false, j)
    rw [permOf_apply, permOf_apply] at hj
    exact (Prod.mk.injEq _ _ _ _).mp hj |>.2
  have h2 : ∀ j : Fin 8, ssum a j = ssum b j := by
    intro j
    have hj := Equiv.ext_iff.mp h (false, j)
    rw [permOf_apply, permOf_apply] at hj
    have hj1 := (Prod.mk.injEq _ _ _ _).mp hj |>.1
    simpa using hj1
  have hik : i = k := by
    have h7 := h1 7
    rwa [pi_apply_seven i, pi_apply_seven k] at h7
  have hab : a = b := ssum_inj a b h2
  simp [hik, hab]

def invU (u : Bool × Fin 8) : Bool × Fin 8 :=
  if u.2 = 7 then u else (xor u.1 true, u.2)

lemma loop_inv : ∀ u p : Bool × Fin 8,
    loopMul (invU u) (loopMul u p) = p ∧ loopMul u (loopMul (invU u) p) = p := by
  decide

/-- Left translation by `u` on the loop `M`, as a permutation. -/
def genP (u : Bool × Fin 8) : Equiv.Perm (Bool × Fin 8) where
  toFun p := loopMul u p
  invFun p := loopMul (invU u) p
  left_inv p := (loop_inv u p).1
  right_inv p := (loop_inv u p).2

lemma genP_apply (u p : Bool × Fin 8) : genP u p = loopMul u p := rfl

lemma genP_mem (u : Bool × Fin 8) : genP u ∈ G16 :=
  Subgroup.subset_closure ⟨u, fun p => rfl⟩

lemma kern0 : permOf (7, ![true, false, false, false]) ∈ G16 := by
  have h : permOf (7, ![true, false, false, false]) =
      genP (true, 6) * genP (false, 4) * genP (false, 3) := by
    apply Equiv.ext
    intro p
    fin_cases p <;> first | rfl | decide
  rw [h]
  exact mul_mem (mul_mem (genP_mem _) (genP_mem _)) (genP_mem _)

lemma kern1 : permOf (7, ![false, true, false, false]) ∈ G16 := by
  have h : permOf (7, ![false, true, false, false]) =
      genP (false, 3) * genP (false, 1) * genP (false, 0) := by
    apply Equiv.ext
    intro p
    fin_cases p <;> first | rfl | decide
  rw [h]
  exact mul_mem (mul_mem (genP_mem _) (genP_mem _)) (genP_mem _)

lemma kern2 : permOf (7, ![false, false, true, false]) ∈ G16 := by
  have h : permOf (7, ![false, false, true, false]) =
      genP (true, 6) * genP (false, 5) * genP (false, 1) := by
    apply Equiv.ext
    intro p
    fin_cases p <;> first | rfl | decide
  rw [h]
  exact mul_mem (mul_mem (genP_mem _) (genP_mem _)) (genP_mem _)

lemma kern3 : permOf (7, ![false, false, false, true]) ∈ G16 := by
  have h : permOf (7, ![false, false, false, true]) =
      genP (true, 5) * genP (false, 4) * genP (false, 0) := by
    apply Equiv.ext
    intro p
    fin_cases p <;> first | rfl | decide
  rw [h]
  exact mul_mem (mul_mem (genP_mem _) (genP_mem _)) (genP_mem _)

lemma permOf_seven_mem (a : Fin 4 → Bool) : permOf (7, a) ∈ G16 := by
  have h : permOf (7, a) =
      (if a 0 then permOf (7, ![true, false, false, false]) else 1) *
      (if a 1 then permOf (7, ![false, true, false, false]) else 1) *
      (if a 2 then permOf (7, ![false, false, true, false]) else 1) *
      (if a 3 then permOf (7, ![false, false, false, true]) else 1) := by
    apply Equiv.ext
    rintro ⟨b, j⟩
    fin_cases j <;>
      cases ha0 : a 0 <;> cases ha1 : a 1 <;> cases ha2 : a 2 <;> cases ha3 : a 3 <;>
      simp [permOf_apply, ssum, bas, pi_seven, ha0, ha1, ha2, ha3]
  rw [h]
  refine mul_mem (mul_mem (mul_mem ?_ ?_) ?_) ?_ <;> split_ifs with hh
  · exact kern0
  · exact one_mem _
  · exact kern1
  · exact one_mem _
  · exact kern2
  · exact one_mem _
  · exact kern3
  · exact one_mem _

lemma permOf_mem (ia : Fin 8 × (Fin 4 → Bool)) : permOf ia ∈ G16 := by
  obtain ⟨i, a⟩ := ia
  obtain ⟨a1, ha1⟩ := ssum_pull a i
  obtain ⟨a2, ha2⟩ := sg_pull i
  obtain ⟨t, ht⟩ := ssum_xor a1 a2
  have h : permOf (i, a) = permOf (7, t) * genP (false, i) := by
    apply Equiv.ext
    rintro ⟨b, j⟩
    have h1 : ssum t (pi i j) = xor (ssum a j) (sg i j) := by
      rw [ht (pi i j), ha1 (pi i j), ha2 (pi i j), pi_inv i j]
    simp only [Equiv.Perm.mul_apply, permOf_apply, genP_apply]
    have e1 : loopMul (false, i) (b, j) = (xor b (sg i j), pi i j) := by
      cases b <;> rfl
    simp only [e1, pi_seven, h1]
    cases b <;> cases h1' : ssum a j <;> cases h2' : sg i j <;> rfl
  rw [h]
  exact mul_mem (permOf_seven_mem t) (genP_mem _)

end OMA.Aux487683

open OMA.Aux487683

theorem OMA.solution : type_of% @OMA.S_mo_487683.main := by
  have hset : (G16 : Set (Equiv.Perm (Bool × Fin 8))) =
      ↑(Finset.image permOf Finset.univ) := by
    apply Set.Subset.antisymm
    · intro σ hσ
      have hσ' : σ ∈ G16 := hσ
      clear hσ
      induction hσ' using Subgroup.closure_induction with
      | mem x hx =>
        obtain ⟨u, hu⟩ := hx
        obtain ⟨c, i⟩ := u
        obtain ⟨a, ha⟩ := gen_pat c i
        refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(i, a), Finset.mem_univ _, ?_⟩)
        apply Equiv.ext
        rintro ⟨b, j⟩
        have hbj := hu (b, j)
        rw [permOf_apply, hbj]
        show (xor b (ssum a j), pi i j) = (xor (xor c b) (sg i j), pi i j)
        rw [ha j]
        cases b <;> cases c <;> cases hsg : sg i j <;> rfl
      | one =>
        refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(7, fun _ => false), Finset.mem_univ _, ?_⟩)
        apply Equiv.ext
        rintro ⟨b, j⟩
        rw [permOf_apply, pi_seven]
        simp [ssum]
      | mul x y _ _ ihx ihy =>
        obtain ⟨⟨i, a⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ihx)
        obtain ⟨⟨k, b⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ihy)
        obtain ⟨m, hm⟩ := pi_comp i k
        obtain ⟨a1, ha1⟩ := ssum_pull a k
        obtain ⟨c, hc⟩ := ssum_xor b a1
        refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(m, c), Finset.mem_univ _, ?_⟩)
        apply Equiv.ext
        rintro ⟨bb, j⟩
        simp only [Equiv.Perm.mul_apply, permOf_apply]
        rw [hm j, hc j, ha1 j]
        cases bb <;> cases hb' : ssum b j <;> cases ha' : ssum a (pi k j) <;> rfl
      | inv x _ ih =>
        obtain ⟨⟨i, a⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ih)
        obtain ⟨c, hc⟩ := ssum_pull a i
        refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(i, c), Finset.mem_univ _, ?_⟩)
        apply Equiv.ext
        rintro ⟨bb, j⟩
        rw [Equiv.Perm.inv_def, eq_comm, Equiv.symm_apply_eq]
        simp only [permOf_apply]
        rw [pi_inv i j, hc j]
        cases bb <;> cases ha' : ssum a (pi i j) <;> rfl
    · intro σ hσ
      obtain ⟨ia, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hσ)
      exact permOf_mem ia
  show Nat.card ↥(G16 : Set (Equiv.Perm (Bool × Fin 8))) = 128
  rw [Nat.card_coe_set_eq, hset, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ permOf_inj, Finset.card_univ]
  simp [Fintype.card_prod, Fintype.card_pi]
