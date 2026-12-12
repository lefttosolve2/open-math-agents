import OMAStatements.S_mo_478936
import Mathlib

/-!
Everything reduces to the facts that a spin squares to `1` and that the
sublattice parities of two adjacent sites multiply to `-1`.  The single-edge
energy only depends on `a = σ_u σ_v` and `b = τ_u τ_v`, giving four cases.
The global statement follows from a general lemma on finite sums of terms
bounded below by `k` (induction on the number of edges).
-/

open OMA.S_mo_478936 in
theorem OMA.solution : type_of% @OMA.S_mo_478936.main := by
  have hpar : ∀ p : ℤ × ℤ, isSpin (sublatticeParity p) := by
    intro p
    unfold sublatticeParity
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hadj : ∀ p q : ℤ × ℤ, isAdj p q → sublatticeParity p * sublatticeParity q = -1 := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    simp only [isAdj] at h
    simp only [sublatticeParity]
    split_ifs <;> omega
  have hq : ∀ s : ℤ, isSpin s → (s : ℚ) = 1 ∨ (s : ℚ) = -1 := by
    intro s hs
    rcases hs with h | h <;> simp [h]
  have hsq : ∀ s : ℤ, isSpin s → (s : ℚ) * (s : ℚ) = 1 := by
    intro s hs
    rcases hq s hs with h | h <;> rw [h] <;> norm_num
  have hsZ : ∀ s : ℤ, isSpin s → s * s = 1 := by
    rintro s (rfl | rfl) <;> decide
  have hmulZ : ∀ a b : ℤ, isSpin a → isSpin b → isSpin (a * b) := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> unfold isSpin <;> decide
  have hprod : ∀ x y : ℚ, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) → (x * y = 1 ∨ x * y = -1) := by
    rintro x y (rfl | rfl) (rfl | rfl) <;> norm_num
  have hc : ∀ (K k : ℚ) (e1 e2 sp tp sq tq : ℤ), e1 * e2 = -1 →
      edgeEnergy K K k (e1 * sp) tp (e2 * sq) tq = edgeEnergy (-K) K (-k) sp tp sq tq := by
    intro K k e1 e2 sp tp sq tq h
    have hE : (e1 : ℚ) * (e2 : ℚ) = -1 := by exact_mod_cast h
    simp only [edgeEnergy, Int.cast_mul]
    linear_combination (-(K * sp * sq + k * sp * sq * tp * tq)) * hE
  have hd : ∀ (K k : ℚ) (e1 e2 sp tp sq tq : ℤ), e1 * e2 = -1 →
      edgeEnergy K K k (e1 * sp) (e1 * tp) (e2 * sq) (e2 * tq) =
        edgeEnergy (-K) (-K) k sp tp sq tq := by
    intro K k e1 e2 sp tp sq tq h
    have hE : (e1 : ℚ) * (e2 : ℚ) = -1 := by exact_mod_cast h
    simp only [edgeEnergy, Int.cast_mul]
    linear_combination
      (-(K * sp * sq + K * tp * tq + k * sp * sq * tp * tq * (e1 * e2 - 1))) * hE
  have H : ∀ (K k a b : ℚ), k < -2 * K → k < 2 * K → (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
      k ≤ -(K * a + K * b + k * a * b) ∧
      (-(K * a + K * b + k * a * b) = k ↔ a * b = -1) ∧
      (a * b = 1 → 0 < -2 * k - 2 * K ∧ 0 < -2 * k + 2 * K ∧
        (-(K * a + K * b + k * a * b) - k = -2 * k - 2 * K ∨
         -(K * a + K * b + k * a * b) - k = -2 * k + 2 * K)) := by
    rintro K k a b h1 h2 (rfl | rfl) (rfl | rfl)
    · exact ⟨by linarith, ⟨fun h => by linarith, fun h => by norm_num at h⟩,
        fun _ => ⟨by linarith, by linarith, Or.inl (by ring)⟩⟩
    · exact ⟨by linarith, ⟨fun _ => by norm_num, fun _ => by ring⟩, fun h => by norm_num at h⟩
    · exact ⟨by linarith, ⟨fun _ => by norm_num, fun _ => by ring⟩, fun h => by norm_num at h⟩
    · exact ⟨by linarith, ⟨fun h => by linarith, fun h => by norm_num at h⟩,
        fun _ => ⟨by linarith, by linarith, Or.inr (by ring)⟩⟩
  have hcast : ∀ (su tu sv tv z : ℤ),
      ((su * tu) * (sv * tv) = z ↔ ((su : ℚ) * sv) * ((tu : ℚ) * tv) = (z : ℚ)) := by
    intro su tu sv tv z
    constructor
    · intro h
      have h' : (((su * tu) * (sv * tv) : ℤ) : ℚ) = (z : ℚ) := by rw [h]
      push_cast at h'
      linarith
    · intro h
      have h' : (((su * tu) * (sv * tv) : ℤ) : ℚ) = (z : ℚ) := by
        push_cast
        linarith
      exact Int.cast_injective h'
  have P2 : ∀ (K k : ℚ), k < -2 * K → k < 2 * K →
      ∀ su tu sv tv : ℤ, isSpin su → isSpin tu → isSpin sv → isSpin tv →
        k ≤ edgeEnergy K K k su tu sv tv ∧
        (edgeEnergy K K k su tu sv tv = k ↔ (su * tu) * (sv * tv) = -1) ∧
        ((su * tu) * (sv * tv) = 1 →
          0 < -2 * k - 2 * K ∧ 0 < -2 * k + 2 * K ∧
          (edgeEnergy K K k su tu sv tv - k = -2 * k - 2 * K ∨
           edgeEnergy K K k su tu sv tv - k = -2 * k + 2 * K)) := by
    intro K k h1 h2 su tu sv tv hsu htu hsv htv
    obtain ⟨c1, c2, c3⟩ := H K k ((su : ℚ) * sv) ((tu : ℚ) * tv) h1 h2
      (hprod _ _ (hq su hsu) (hq sv hsv)) (hprod _ _ (hq tu htu) (hq tv htv))
    have hE : edgeEnergy K K k su tu sv tv =
        -(K * ((su : ℚ) * sv) + K * ((tu : ℚ) * tv) + k * ((su : ℚ) * sv) * ((tu : ℚ) * tv)) := by
      simp only [edgeEnergy]
      ring
    have i1 := hcast su tu sv tv (-1)
    simp only [Int.cast_neg, Int.cast_one] at i1
    have i2 := hcast su tu sv tv 1
    simp only [Int.cast_one] at i2
    rw [hE]
    exact ⟨c1, c2.trans i1.symm, fun h => c3 (i2.mp h)⟩
  have S : ∀ (m : ℕ) (f : Fin m → ℚ) (k : ℚ), (∀ i, k ≤ f i) →
      (m : ℚ) * k ≤ finSumQ m f ∧ (finSumQ m f = (m : ℚ) * k ↔ ∀ i, f i = k) := by
    intro m
    induction m with
    | zero =>
      intro f k _
      refine ⟨?_, ?_⟩
      · show ((0 : ℕ) : ℚ) * k ≤ 0
        simp
      · constructor
        · intro _ i
          exact i.elim0
        · intro _
          show (0 : ℚ) = ((0 : ℕ) : ℚ) * k
          simp
    | succ m ih =>
      intro f k hf
      obtain ⟨a, b⟩ := ih (fun i => f i.succ) k (fun i => hf i.succ)
      have h0 := hf 0
      have e : finSumQ (m + 1) f = f 0 + finSumQ m (fun i => f i.succ) := rfl
      rw [e]
      push_cast
      refine ⟨by linarith, ?_⟩
      constructor
      · intro h
        have h1 : f 0 = k := by linarith
        have h2 : finSumQ m (fun i => f i.succ) = (m : ℚ) * k := by linarith
        have h3 := b.mp h2
        intro i
        induction i using Fin.cases with
        | zero => exact h1
        | succ j => exact h3 j
      · intro h
        have h2 := b.mpr (fun i => h i.succ)
        rw [h2, h 0]
        ring
  have T1 : ∀ (K k : ℚ) (η s : ℤ), isSpin η → isSpin s →
      edgeEnergy K K k 1 η s (-η * s) = k := by
    intro K k η s hη hs
    have a1 := hsq η hη
    have a2 := hsq s hs
    simp only [edgeEnergy]
    push_cast
    linear_combination (K * s + k * s * s) * a1 + k * a2
  have T2 : ∀ (K k : ℚ) (η s : ℤ), isSpin η → isSpin s →
      edgeEnergy K K k (-1) (-η) s (-η * s) = k := by
    intro K k η s hη hs
    have a1 := hsq η hη
    have a2 := hsq s hs
    simp only [edgeEnergy]
    push_cast
    linear_combination (-(K * s) + k * s * s) * a1 + k * a2
  refine ⟨⟨hpar, hadj, ?_, ?_, ?_⟩, P2, ?_, ?_⟩
  · intro K k p q σ τ h
    exact hc K k _ _ _ _ _ _ (hadj p q h)
  · intro K k p q σ τ h
    exact hd K k _ _ _ _ _ _ (hadj p q h)
  · rintro K k α β ha hb hK hk ⟨h1, h2, h3⟩
    rcases hq α ha with h | h <;> rcases hq β hb with h' | h' <;> rw [h] at h1 h3 <;>
      rw [h'] at h2 h3
    · linarith
    · exact hK (le_antisymm (by linarith) (by linarith))
    · exact hK (le_antisymm (by linarith) (by linarith))
    · linarith
  · intro m edges K k h1 h2 hE
    have first : ∀ σ τ : ℤ × ℤ → ℤ, (∀ p, isSpin (σ p)) → (∀ p, isSpin (τ p)) →
        (m : ℚ) * k ≤ hamiltonian m edges K K k σ τ ∧
        (hamiltonian m edges K K k σ τ = (m : ℚ) * k ↔
          ∀ e : Fin m, (σ (edges e).1 * τ (edges e).1) *
            (σ (edges e).2 * τ (edges e).2) = -1) := by
      intro σ τ hσ hτ
      obtain ⟨A, B⟩ := S m (fun e => edgeEnergy K K k (σ (edges e).1) (τ (edges e).1)
        (σ (edges e).2) (τ (edges e).2)) k
        (fun e => (P2 K k h1 h2 _ _ _ _ (hσ _) (hτ _) (hσ _) (hτ _)).1)
      exact ⟨A, B.trans (forall_congr' (fun e =>
        (P2 K k h1 h2 _ _ _ _ (hσ _) (hτ _) (hσ _) (hτ _)).2.1))⟩
    refine ⟨first, ?_⟩
    intro σ c hσ hc'
    refine ((first σ _ hσ (fun p => hmulZ _ _ (hmulZ _ _ hc' (hpar p)) (hσ p))).2).mpr ?_
    intro e
    show (σ (edges e).1 * (c * sublatticeParity (edges e).1 * σ (edges e).1)) *
      (σ (edges e).2 * (c * sublatticeParity (edges e).2 * σ (edges e).2)) = -1
    have s1 := hsZ _ (hσ (edges e).1)
    have s2 := hsZ _ (hσ (edges e).2)
    have sc := hsZ _ hc'
    have he := hadj _ _ (hE e)
    linear_combination
      (σ (edges e).2 * σ (edges e).2 * (c * c) *
        (sublatticeParity (edges e).1 * sublatticeParity (edges e).2)) * s1 +
      ((c * c) * (sublatticeParity (edges e).1 * sublatticeParity (edges e).2)) * s2 +
      (sublatticeParity (edges e).1 * sublatticeParity (edges e).2) * sc + he
  · intro K k ηv s1 s2 s3 s4 hη h1 h2 h3 h4
    refine ⟨?_, ?_⟩
    · rw [T1 K k ηv s1 hη h1, T1 K k ηv s2 hη h2, T1 K k ηv s3 hη h3, T1 K k ηv s4 hη h4]
      ring
    · rw [T2 K k ηv s1 hη h1, T2 K k ηv s2 hη h2, T2 K k ηv s3 hη h3, T2 K k ηv s4 hη h4]
      ring
