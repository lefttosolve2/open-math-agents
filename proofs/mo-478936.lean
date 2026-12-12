import OMAStatements.S_mo_478936
import Mathlib

open OMA.S_mo_478936

namespace OMA.P_mo_478936

theorem paritySpin (p : ℤ × ℤ) : isSpin (sublatticeParity p) := by
  unfold sublatticeParity isSpin
  split <;> simp

theorem parityAdj (p q : ℤ × ℤ) (h : isAdj p q) :
    sublatticeParity p * sublatticeParity q = -1 := by
  unfold sublatticeParity
  split <;> split <;> norm_num
  all_goals rcases h with h | h | h | h <;> omega

theorem flipOne (K k : ℚ) (p q : ℤ × ℤ) (σ τ : ℤ × ℤ → ℤ) (h : isAdj p q) :
    edgeEnergy K K k (sublatticeParity p * σ p) (τ p)
      (sublatticeParity q * σ q) (τ q) =
    edgeEnergy (-K) K (-k) (σ p) (τ p) (σ q) (τ q) := by
  have ha := parityAdj p q h
  rcases paritySpin p with hp | hp <;> rcases paritySpin q with hq | hq <;>
    rw [hp, hq] at ha ⊢ <;> norm_num at ha <;> norm_num [edgeEnergy] <;> ring

theorem flipBoth (K k : ℚ) (p q : ℤ × ℤ) (σ τ : ℤ × ℤ → ℤ) (h : isAdj p q) :
    edgeEnergy K K k (sublatticeParity p * σ p) (sublatticeParity p * τ p)
      (sublatticeParity q * σ q) (sublatticeParity q * τ q) =
    edgeEnergy (-K) (-K) k (σ p) (τ p) (σ q) (τ q) := by
  have ha := parityAdj p q h
  rcases paritySpin p with hp | hp <;> rcases paritySpin q with hq | hq <;>
    rw [hp, hq] at ha ⊢ <;> norm_num at ha <;> norm_num [edgeEnergy] <;> ring

theorem obstruction (K k : ℚ) (α β : ℤ) (ha : isSpin α) (hb : isSpin β)
    (hK : K ≠ 0) (hk : k < 0) :
    ¬ (0 ≤ (α : ℚ) * K ∧ 0 ≤ (β : ℚ) * K ∧ 0 ≤ (α : ℚ) * (β : ℚ) * k) := by
  rintro ⟨h1, h2, h3⟩
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    norm_num at h1 h2 h3 <;> first | linarith | exact hK (by linarith)

theorem spectrum (K k : ℚ) (h₁ : k < -2 * K) (h₂ : k < 2 * K)
    (su tu sv tv : ℤ) (hsu : isSpin su) (htu : isSpin tu) (hsv : isSpin sv)
    (htv : isSpin tv) :
    k ≤ edgeEnergy K K k su tu sv tv ∧
      (edgeEnergy K K k su tu sv tv = k ↔ (su * tu) * (sv * tv) = -1) ∧
      ((su * tu) * (sv * tv) = 1 →
        0 < -2 * k - 2 * K ∧ 0 < -2 * k + 2 * K ∧
        (edgeEnergy K K k su tu sv tv - k = -2 * k - 2 * K ∨
         edgeEnergy K K k su tu sv tv - k = -2 * k + 2 * K)) := by
  have hneg : k < 0 := by linarith
  have hminus : 0 < -2 * k - 2 * K := by linarith
  have hplus : 0 < -2 * k + 2 * K := by linarith
  rcases hsu with rfl | rfl <;> rcases htu with rfl | rfl <;>
    rcases hsv with rfl | rfl <;> rcases htv with rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [edgeEnergy, hminus, hplus]
  all_goals first
    | solve | linarith
    | solve | ring
    | solve | intro h; linarith
    | refine ⟨by linarith, by linarith, ?_⟩
      first | (left; linarith) | (right; linarith)

theorem sumBound (k : ℚ) (m : ℕ) (f : Fin m → ℚ) (h : ∀ i, k ≤ f i) :
    (m : ℚ) * k ≤ finSumQ m f ∧
      (finSumQ m f = (m : ℚ) * k ↔ ∀ i, f i = k) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, finSumQ, le_refl, true_and, true_iff]
    intro i
    exact Fin.elim0 i
  | succ m ih =>
    obtain ⟨hb, he⟩ := ih (fun i => f i.succ) (fun i => h i.succ)
    have h0 := h 0
    rw [finSumQ, Nat.cast_succ]
    refine ⟨by linarith, ?_⟩
    constructor
    · intro heq i
      have hfirst : f 0 = k := by linarith
      have hrest : finSumQ m (fun i => f i.succ) = (m : ℚ) * k := by linarith
      exact Fin.cases hfirst (he.mp hrest) i
    · intro hall
      have hfirst := hall 0
      have hrest := he.mpr (fun i => hall i.succ)
      linarith

theorem spinMul {a b : ℤ} (ha : isSpin a) (hb : isSpin b) : isSpin (a * b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num [isSpin]

theorem spinCancel {a : ℤ} (b : ℤ) (ha : isSpin a) : a * (b * a) = b := by
  rcases ha with rfl | rfl <;> ring

theorem localEnergy (K k : ℚ) (v η s : ℤ) (hv : isSpin v)
    (hη : isSpin η) (hs : isSpin s) :
    edgeEnergy K K k v (v * η) s (-η * s) = k := by
  rcases hv with rfl | rfl <;> rcases hη with rfl | rfl <;>
    rcases hs with rfl | rfl <;> norm_num [edgeEnergy] <;> ring

end OMA.P_mo_478936

open OMA.P_mo_478936

theorem OMA.solution : type_of% @OMA.S_mo_478936.main := by
  refine ⟨⟨paritySpin, parityAdj, flipOne, flipBoth, obstruction⟩, spectrum, ?_, ?_⟩
  · intro m edges K k h₁ h₂ hadj
    have bounds (σ τ : ℤ × ℤ → ℤ) (hσ : ∀ p, isSpin (σ p))
        (hτ : ∀ p, isSpin (τ p)) (i : Fin m) :=
      spectrum K k h₁ h₂ _ _ _ _ (hσ (edges i).1) (hτ (edges i).1)
        (hσ (edges i).2) (hτ (edges i).2)
    have global (σ τ : ℤ × ℤ → ℤ) (hσ : ∀ p, isSpin (σ p))
        (hτ : ∀ p, isSpin (τ p)) :
        (m : ℚ) * k ≤ hamiltonian m edges K K k σ τ ∧
        (hamiltonian m edges K K k σ τ = (m : ℚ) * k ↔
          ∀ i : Fin m, (σ (edges i).1 * τ (edges i).1) *
            (σ (edges i).2 * τ (edges i).2) = -1) := by
      unfold hamiltonian
      obtain ⟨hb, he⟩ := sumBound k m _ (fun i => (bounds σ τ hσ hτ i).1)
      exact ⟨hb, he.trans ⟨fun h i => (bounds σ τ hσ hτ i).2.1.mp (h i),
        fun h i => (bounds σ τ hσ hτ i).2.1.mpr (h i)⟩⟩
    refine ⟨global, ?_⟩
    intro σ c hσ hc
    refine (global σ _ hσ (fun p => spinMul (spinMul hc (paritySpin p)) (hσ p))).2.mpr ?_
    intro i
    rw [spinCancel _ (hσ (edges i).1), spinCancel _ (hσ (edges i).2)]
    calc
      (c * sublatticeParity (edges i).1) * (c * sublatticeParity (edges i).2) =
          (c * c) * (sublatticeParity (edges i).1 * sublatticeParity (edges i).2) := by ring
      _ = -1 := by
        rw [parityAdj _ _ (hadj i)]
        rcases hc with rfl | rfl <;> norm_num
  · intro K k η s1 s2 s3 s4 hη hs1 hs2 hs3 hs4
    have hp (s : ℤ) (hs : isSpin s) : edgeEnergy K K k 1 η s (-η * s) = k := by
      simpa using localEnergy K k 1 η s (Or.inl rfl) hη hs
    have hn (s : ℤ) (hs : isSpin s) : edgeEnergy K K k (-1) (-η) s (-η * s) = k := by
      simpa using localEnergy K k (-1) η s (Or.inr rfl) hη hs
    simp only [hp s1 hs1, hp s2 hs2, hp s3 hs3, hp s4 hs4,
      hn s1 hs1, hn s2 hs2, hn s3 hs3, hn s4 hs4]
    constructor <;> ring
