import Mathlib

namespace OMA.S_mo_293654

/-- An `m`-cochain on a `k`-algebra `A` with values in `k` is an `(m + 1)`-multilinear map. -/
abbrev Cochain (k A : Type*) [CommRing k] [Ring A] [Algebra k A] (m : ℕ) :=
  MultilinearMap k (fun _ : Fin (m + 1) => A) k

/-- The cyclic permutation operator `λ` on `m`-cochains:
`(λ φ)(a₀, ..., a_m) = (-1)^m φ(a_m, a₀, ..., a_{m-1})`. -/
def cyclicOp {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {m : ℕ}
    (φ : Cochain k A m) : Cochain k A m :=
  ((-1 : k) ^ m) • φ.domDomCongr (Equiv.addRight (1 : Fin (m + 1))).symm

/-- Argument tuple for the `i`-th Hochschild face map `(a₀, ..., a_i * a_{i+1}, ..., a_{m+1})`. -/
def faceArgs {A : Type*} [Mul A] {m : ℕ} (i : Fin (m + 1))
    (a : Fin (m + 2) → A) (j : Fin (m + 1)) : A :=
  if j.val < i.val then a j.castSucc
  else if j.val = i.val then a i.castSucc * a i.succ
  else a j.succ

/-- The `i`-th face map sending an `m`-cochain to an `(m + 1)`-cochain. -/
def faceMap {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {m : ℕ}
    (i : Fin (m + 1)) (φ : Cochain k A m) : Cochain k A (m + 1) where
  toFun a := φ (faceArgs i a)
  map_update_add' a r x y := by
    have hlt (hr : r.val < i.val) (z : A) :
        faceArgs i (Function.update a r z) =
          Function.update (faceArgs i a) ⟨r.val, by omega⟩ z := by
      ext j; simp only [faceArgs, Function.update_apply]
      split_ifs <;> simp_all [Fin.ext_iff] <;> omega
    have hleft (hr : r.val = i.val) (z : A) :
        faceArgs i (Function.update a r z) =
          Function.update (faceArgs i a) i (z * a i.succ) := by
      ext j; simp only [faceArgs, Function.update_apply]
      split_ifs <;> simp_all [Fin.ext_iff]; omega
    have hright (hr : r.val = i.val + 1) (z : A) :
        faceArgs i (Function.update a r z) =
          Function.update (faceArgs i a) i (a i.castSucc * z) := by
      ext j; simp only [faceArgs, Function.update_apply]
      split_ifs <;> simp_all [Fin.ext_iff]; omega
    have hgt (hr : i.val + 1 < r.val) (z : A) :
        faceArgs i (Function.update a r z) =
          Function.update (faceArgs i a) ⟨r.val - 1, by omega⟩ z := by
      ext j; simp only [faceArgs, Function.update_apply]
      split_ifs <;> simp_all [Fin.ext_iff] <;> omega
    rcases Nat.lt_trichotomy r.val i.val with h | h | h
    · rw [hlt h, hlt h, hlt h, φ.map_update_add]
    · rw [hleft h, hleft h, hleft h, add_mul, φ.map_update_add]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h' | h'
      · rw [hright h'.symm, hright h'.symm, hright h'.symm, mul_add, φ.map_update_add]
      · rw [hgt h', hgt h', hgt h', φ.map_update_add]
  map_update_smul' a r c x := by
    have hlt (hr : r.val < i.val) (z : A) :
        faceArgs i (Function.update a r z) =
          Function.update (faceArgs i a) ⟨r.val, by omega⟩ z := by
      ext j; simp only [faceArgs, Function.update_apply]
      split_ifs <;> simp_all [Fin.ext_iff] <;> omega
    have hleft (hr : r.val = i.val) (z : A) :
        faceArgs i (Function.update a r z) =
          Function.update (faceArgs i a) i (z * a i.succ) := by
      ext j; simp only [faceArgs, Function.update_apply]
      split_ifs <;> simp_all [Fin.ext_iff]; omega
    have hright (hr : r.val = i.val + 1) (z : A) :
        faceArgs i (Function.update a r z) =
          Function.update (faceArgs i a) i (a i.castSucc * z) := by
      ext j; simp only [faceArgs, Function.update_apply]
      split_ifs <;> simp_all [Fin.ext_iff]; omega
    have hgt (hr : i.val + 1 < r.val) (z : A) :
        faceArgs i (Function.update a r z) =
          Function.update (faceArgs i a) ⟨r.val - 1, by omega⟩ z := by
      ext j; simp only [faceArgs, Function.update_apply]
      split_ifs <;> simp_all [Fin.ext_iff] <;> omega
    rcases Nat.lt_trichotomy r.val i.val with h | h | h
    · rw [hlt h, hlt h, φ.map_update_smul]
    · rw [hleft h, hleft h, Algebra.smul_mul_assoc, φ.map_update_smul]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h' | h'
      · rw [hright h'.symm, hright h'.symm, Algebra.mul_smul_comm, φ.map_update_smul]
      · rw [hgt h', hgt h', φ.map_update_smul]

/-- Argument tuple for the wrap-around Hochschild face `(a_{m+1} * a₀, a₁, ..., a_m)`. -/
def wrapArgs {A : Type*} [Mul A] {m : ℕ}
    (a : Fin (m + 2) → A) (j : Fin (m + 1)) : A :=
  if j.val = 0 then a (Fin.last (m + 1)) * a 0 else a j.castSucc

/-- The wrap-around face map sending an `m`-cochain to an `(m + 1)`-cochain. -/
def wrapMap {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {m : ℕ}
    (φ : Cochain k A m) : Cochain k A (m + 1) where
  toFun a := φ (wrapArgs a)
  map_update_add' a r x y := by
    have h0 (z : A) : wrapArgs (Function.update a 0 z) =
        Function.update (wrapArgs a) 0 (a (Fin.last (m + 1)) * z) := by
      ext j; rcases eq_or_ne j 0 with rfl | hj
      · simp [wrapArgs, Fin.ext_iff]
      · have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
        simp [wrapArgs, hj, hj0, Fin.ext_iff]
    have hlast (z : A) : wrapArgs (Function.update a (Fin.last (m + 1)) z) =
        Function.update (wrapArgs a) 0 (z * a 0) := by
      ext j; rcases eq_or_ne j 0 with rfl | hj
      · simp [wrapArgs, Fin.ext_iff]
      · have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
        have hjl : j.val ≠ m + 1 := by omega
        simp [wrapArgs, hj, hj0, hjl, Fin.ext_iff]
    have hmid (hr0 : 0 < r.val) (hr1 : r.val < m + 1) (z : A) :
        wrapArgs (Function.update a r z) =
          Function.update (wrapArgs a) ⟨r.val, hr1⟩ z := by
      ext j; rcases eq_or_ne j ⟨r.val, hr1⟩ with rfl | hj
      · have hne0 : (⟨r.val, hr1⟩ : Fin (m + 1)).val ≠ 0 := by dsimp; omega
        simp [wrapArgs, hne0]
      · by_cases hj0 : j.val = 0
        · have hrne0 : r ≠ 0 := fun h => by simp [h] at hr0
          have hrnel : r ≠ Fin.last (m + 1) := fun h => by simp [h] at hr1
          simp [wrapArgs, hj, hj0, hrne0.symm, hrnel.symm]
        · have hne : j.castSucc ≠ r := fun h => hj (Fin.ext (by simpa [Fin.ext_iff] using h))
          simp [wrapArgs, hj, hj0, hne]
    by_cases hr0 : r.val = 0
    · obtain rfl : r = 0 := Fin.ext hr0
      rw [h0, h0, h0, mul_add, φ.map_update_add]
    · by_cases hr1 : r.val = m + 1
      · obtain rfl : r = Fin.last (m + 1) := Fin.ext hr1
        rw [hlast, hlast, hlast, add_mul, φ.map_update_add]
      · rw [hmid (Nat.pos_of_ne_zero hr0) (by omega), hmid (Nat.pos_of_ne_zero hr0) (by omega),
          hmid (Nat.pos_of_ne_zero hr0) (by omega), φ.map_update_add]
  map_update_smul' a r c x := by
    have h0 (z : A) : wrapArgs (Function.update a 0 z) =
        Function.update (wrapArgs a) 0 (a (Fin.last (m + 1)) * z) := by
      ext j; rcases eq_or_ne j 0 with rfl | hj
      · simp [wrapArgs, Fin.ext_iff]
      · have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
        simp [wrapArgs, hj, hj0, Fin.ext_iff]
    have hlast (z : A) : wrapArgs (Function.update a (Fin.last (m + 1)) z) =
        Function.update (wrapArgs a) 0 (z * a 0) := by
      ext j; rcases eq_or_ne j 0 with rfl | hj
      · simp [wrapArgs, Fin.ext_iff]
      · have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
        have hjl : j.val ≠ m + 1 := by omega
        simp [wrapArgs, hj, hj0, hjl, Fin.ext_iff]
    have hmid (hr0 : 0 < r.val) (hr1 : r.val < m + 1) (z : A) :
        wrapArgs (Function.update a r z) =
          Function.update (wrapArgs a) ⟨r.val, hr1⟩ z := by
      ext j; rcases eq_or_ne j ⟨r.val, hr1⟩ with rfl | hj
      · have hne0 : (⟨r.val, hr1⟩ : Fin (m + 1)).val ≠ 0 := by dsimp; omega
        simp [wrapArgs, hne0]
      · by_cases hj0 : j.val = 0
        · have hrne0 : r ≠ 0 := fun h => by simp [h] at hr0
          have hrnel : r ≠ Fin.last (m + 1) := fun h => by simp [h] at hr1
          simp [wrapArgs, hj, hj0, hrne0.symm, hrnel.symm]
        · have hne : j.castSucc ≠ r := fun h => hj (Fin.ext (by simpa [Fin.ext_iff] using h))
          simp [wrapArgs, hj, hj0, hne]
    by_cases hr0 : r.val = 0
    · obtain rfl : r = 0 := Fin.ext hr0
      rw [h0, h0, Algebra.mul_smul_comm, φ.map_update_smul]
    · by_cases hr1 : r.val = m + 1
      · obtain rfl : r = Fin.last (m + 1) := Fin.ext hr1
        rw [hlast, hlast, Algebra.smul_mul_assoc, φ.map_update_smul]
      · rw [hmid (Nat.pos_of_ne_zero hr0) (by omega), hmid (Nat.pos_of_ne_zero hr0) (by omega),
          φ.map_update_smul]

/-- The truncated Hochschild boundary `b'` (without the last wrap-around term). -/
def bPrime {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {m : ℕ}
    (φ : Cochain k A m) : Cochain k A (m + 1) :=
  ∑ i : Fin (m + 1), ((-1 : k) ^ (i : ℕ)) • faceMap i φ

/-- The Hochschild coboundary `b` on `m`-cochains. -/
def b {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {m : ℕ}
    (φ : Cochain k A m) : Cochain k A (m + 1) :=
  bPrime φ + ((-1 : k) ^ (m + 1)) • wrapMap φ

/-- A cyclic `m`-cocycle satisfies `b φ = 0` and `λ φ = φ`. -/
def IsCyclicCocycle {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {m : ℕ}
    (φ : Cochain k A m) : Prop :=
  b φ = 0 ∧ cyclicOp φ = φ

/-- Connes' periodicity operator `S : HC^m(A) → HC^{m+2}(A)` at the cocycle level:
`S = -b (1 + 2λ + 3λ² + ... + (m+2)λ^{m+1}) b'`. -/
def periodicityS {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {m : ℕ}
    (φ : Cochain k A m) : Cochain k A (m + 2) :=
  -b (∑ r ∈ Finset.range (m + 2), ((r + 1 : ℕ) : k) • (cyclicOp^[r] (bPrime φ)))

/-- The alternating `(2n + 2)`-tuple `(u⁻¹ - 1, u - 1, ..., u⁻¹ - 1, u - 1)`. -/
def altTuple {A : Type*} [Ring A] (u : Aˣ) (n : ℕ) : Fin (2 * n + 2) → A :=
  fun i => if i.val % 2 = 0 then ((u⁻¹ : Aˣ) : A) - 1 else (u : A) - 1

/-- The odd Connes-Chern pairing `⟨[φ], [u]⟩` for a cyclic `(2n + 1)`-cocycle `φ`
(corresponding to degree `2 * (n + 1) - 1` with `n + 1 ≥ 1`) and `u : Aˣ`. -/
noncomputable def oddPairing {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (n : ℕ) (φ : Cochain k A (2 * n + 1)) (u : Aˣ) : k :=
  ((2 : k) ^ (-(2 * (n + 1) + 1 : ℤ)) /
    ∏ j ∈ Finset.range (n + 1), ((j : k) + 1 / 2)) * φ (altTuple u n)

/-- Compatibility of the odd Connes-Chern pairing with the periodicity operator `S`:
for any odd cyclic `(2n + 1)`-cocycle `φ` over a characteristic-zero field `k`
and any invertible `u : Aˣ`, `⟨[φ], [u]⟩ = ⟨[S φ], [u]⟩`. -/
theorem main : ∀ {k A : Type*} [Field k] [CharZero k] [Ring A] [Algebra k A]
    (n : ℕ) (φ : Cochain k A (2 * n + 1)), IsCyclicCocycle φ → ∀ (u : Aˣ),
    oddPairing n φ u = oddPairing (n + 1) (periodicityS φ) u := by
  sorry

end OMA.S_mo_293654
