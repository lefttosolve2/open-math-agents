-- Upstream: statements/mo-478936.lean (declaration OMA.S_mo_478936.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_478936
import Mathlib

namespace OMA.S_mo_478936

theorem a1 : ∀ p : ℤ × ℤ, isSpin (sublatticeParity p) := by
  intro p
  unfold isSpin sublatticeParity
  split_ifs <;> simp

theorem a2 : ∀ p q : ℤ × ℤ, isAdj p q → sublatticeParity p * sublatticeParity q = -1 := by
  rintro ⟨p1, p2⟩ ⟨q1, q2⟩ h
  unfold isAdj at h
  unfold sublatticeParity
  simp only at h ⊢
  split_ifs <;> omega

theorem a3 : ∀ (K k : ℚ) (p q : ℤ × ℤ) (σ τ : ℤ × ℤ → ℤ), isAdj p q →
    edgeEnergy K K k (sublatticeParity p * σ p) (τ p) (sublatticeParity q * σ q) (τ q) =
      edgeEnergy (-K) K (-k) (σ p) (τ p) (σ q) (τ q) := by
  intro K k p q σ τ h
  have he : ((sublatticeParity p : ℚ) * (sublatticeParity q : ℚ)) = -1 := by exact_mod_cast a2 p q h
  simp only [edgeEnergy]
  push_cast
  linear_combination (-(K * (σ p : ℚ) * (σ q : ℚ) + k * (σ p : ℚ) * (σ q : ℚ) * (τ p : ℚ) * (τ q : ℚ))) * he

theorem a4 : ∀ (K k : ℚ) (p q : ℤ × ℤ) (σ τ : ℤ × ℤ → ℤ), isAdj p q →
    edgeEnergy K K k (sublatticeParity p * σ p) (sublatticeParity p * τ p)
      (sublatticeParity q * σ q) (sublatticeParity q * τ q) =
      edgeEnergy (-K) (-K) k (σ p) (τ p) (σ q) (τ q) := by
  intro K k p q σ τ h
  have he : ((sublatticeParity p : ℚ) * (sublatticeParity q : ℚ)) = -1 := by exact_mod_cast a2 p q h
  simp only [edgeEnergy]
  push_cast
  linear_combination (-(K * (σ p : ℚ) * (σ q : ℚ) + K * (τ p : ℚ) * (τ q : ℚ)) -
    k * (σ p : ℚ) * (σ q : ℚ) * (τ p : ℚ) * (τ q : ℚ) *
      ((sublatticeParity p : ℚ) * (sublatticeParity q : ℚ) - 1)) * he

theorem a5 : ∀ (K k : ℚ) (α β : ℤ), isSpin α → isSpin β → K ≠ 0 → k < 0 →
    ¬ (0 ≤ (α : ℚ) * K ∧ 0 ≤ (β : ℚ) * K ∧ 0 ≤ (α : ℚ) * (β : ℚ) * k) := by
  intro K k α β ha hb hK hk
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rintro ⟨h1, h2, h3⟩ <;> push_cast at h1 h2 h3 <;>
    first | linarith | exact hK (by linarith)

theorem b : ∀ (K k : ℚ), k < -2 * K → k < 2 * K →
      ∀ su tu sv tv : ℤ,
        isSpin su → isSpin tu → isSpin sv → isSpin tv →
        k ≤ edgeEnergy K K k su tu sv tv ∧
        (edgeEnergy K K k su tu sv tv = k ↔ (su * tu) * (sv * tv) = -1) ∧
        ((su * tu) * (sv * tv) = 1 →
          0 < -2 * k - 2 * K ∧
          0 < -2 * k + 2 * K ∧
          (edgeEnergy K K k su tu sv tv - k = -2 * k - 2 * K ∨
           edgeEnergy K K k su tu sv tv - k = -2 * k + 2 * K)) := by
  intro K k h1 h2 su tu sv tv hsu htu hsv htv
  rcases hsu with rfl | rfl <;> rcases htu with rfl | rfl <;> rcases hsv with rfl | rfl <;>
    rcases htv with rfl | rfl <;> simp only [edgeEnergy, Int.cast_one, Int.cast_neg] <;>
    refine ⟨by linarith, ⟨fun h => ?_, fun h => ?_⟩, fun h => ⟨by linarith, by linarith, ?_⟩⟩ <;>
    first | (norm_num at h <;> done) | (exfalso; linarith) | (norm_num <;> done) | (left; ring1) | (right; ring1) | ring1

theorem fs (k : ℚ) : ∀ (m : ℕ) (f : Fin m → ℚ), (∀ e, k ≤ f e) →
    (m : ℚ) * k ≤ finSumQ m f ∧ (finSumQ m f = (m : ℚ) * k ↔ ∀ e, f e = k)
  | 0, f, _ => by simp [finSumQ]
  | m + 1, f, hf => by
    obtain ⟨i1, i2⟩ := fs k m (fun i => f i.succ) (fun i => hf _)
    simp only [finSumQ]
    push_cast
    refine ⟨by linarith [hf 0], ⟨fun h => ?_, fun h => ?_⟩⟩
    · have h0 : f 0 = k := by linarith [hf 0]
      have hs : finSumQ m (fun i => f i.succ) = (m : ℚ) * k := by linarith [hf 0]
      intro e
      exact Fin.cases h0 (fun i => i2.1 hs i) e
    · rw [h 0, i2.2 (fun i => h i.succ)]
      ring

theorem smul {a c : ℤ} (ha : isSpin a) (hc : isSpin c) : isSpin (a * c) := by
  rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;> simp [isSpin]

theorem ssq {a : ℤ} (ha : isSpin a) : a * a = 1 := by
  rcases ha with rfl | rfl <;> norm_num

theorem c : ∀ (m : ℕ) (edges : Fin m → (ℤ × ℤ) × (ℤ × ℤ)) (K k : ℚ),
      k < -2 * K → k < 2 * K →
      (∀ e : Fin m, isAdj (edges e).1 (edges e).2) →
      (∀ σ τ : ℤ × ℤ → ℤ,
        (∀ p, isSpin (σ p)) → (∀ p, isSpin (τ p)) →
        (m : ℚ) * k ≤ hamiltonian m edges K K k σ τ ∧
        (hamiltonian m edges K K k σ τ = (m : ℚ) * k ↔
          ∀ e : Fin m, (σ (edges e).1 * τ (edges e).1) *
            (σ (edges e).2 * τ (edges e).2) = -1)) ∧
      (∀ (σ : ℤ × ℤ → ℤ) (c : ℤ),
        (∀ p, isSpin (σ p)) → isSpin c →
        hamiltonian m edges K K k σ (fun p => c * sublatticeParity p * σ p) =
          (m : ℚ) * k) := by
  intro m edges K k h1 h2 hadj
  have key : ∀ σ τ : ℤ × ℤ → ℤ, (∀ p, isSpin (σ p)) → (∀ p, isSpin (τ p)) →
      (m : ℚ) * k ≤ hamiltonian m edges K K k σ τ ∧
        (hamiltonian m edges K K k σ τ = (m : ℚ) * k ↔
          ∀ e : Fin m, (σ (edges e).1 * τ (edges e).1) * (σ (edges e).2 * τ (edges e).2) = -1) := by
    intro σ τ hσ hτ
    have H := fs k m _ (fun e => (b K k h1 h2 _ _ _ _ (hσ (edges e).1) (hτ (edges e).1)
      (hσ (edges e).2) (hτ (edges e).2)).1)
    exact ⟨H.1, H.2.trans (forall_congr' fun e => (b K k h1 h2 _ _ _ _ (hσ (edges e).1) (hτ (edges e).1)
      (hσ (edges e).2) (hτ (edges e).2)).2.1)⟩
  refine ⟨key, fun σ c hσ hc => ?_⟩
  have hτ : ∀ p, isSpin (c * sublatticeParity p * σ p) := fun p => smul (smul hc (a1 p)) (hσ p)
  refine (key σ _ hσ hτ).2.2 (fun e => ?_)
  have he := a2 _ _ (hadj e)
  have hu := ssq (hσ (edges e).1)
  have hv := ssq (hσ (edges e).2)
  have hcc := ssq hc
  linear_combination (c * c * σ (edges e).1 * σ (edges e).1 * σ (edges e).2 * σ (edges e).2) * he +
    (-(σ (edges e).1 * σ (edges e).1 * σ (edges e).2 * σ (edges e).2)) * hcc +
    (-(σ (edges e).2 * σ (edges e).2)) * hu + (-1) * hv

theorem d1 (K k : ℚ) {η s : ℤ} (hη : isSpin η) (hs : isSpin s) :
    edgeEnergy K K k 1 η s (-η * s) = k := by
  rcases hη with rfl | rfl <;> rcases hs with rfl | rfl <;> simp only [edgeEnergy] <;> push_cast <;> ring

theorem d2 (K k : ℚ) {η s : ℤ} (hη : isSpin η) (hs : isSpin s) :
    edgeEnergy K K k (-1) (-η) s (-η * s) = k := by
  rcases hη with rfl | rfl <;> rcases hs with rfl | rfl <;> simp only [edgeEnergy] <;> push_cast <;> ring

end OMA.S_mo_478936

open OMA.S_mo_478936 in
theorem OMA.solution : type_of% @OMA.S_mo_478936.main :=
  ⟨⟨a1, a2, a3, a4, a5⟩, b, c, fun K k _ _ _ _ _ hη h1 h2 h3 h4 => by
    refine ⟨?_, ?_⟩
    · rw [d1 K k hη h1, d1 K k hη h2, d1 K k hη h3, d1 K k hη h4]; ring
    · rw [d2 K k hη h1, d2 K k hη h2, d2 K k hη h3, d2 K k hη h4]; ring⟩
