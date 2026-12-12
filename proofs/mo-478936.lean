import OMAStatements.S_mo_478936
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_478936

lemma x4_spin_cases {s : ℤ} (h : isSpin s) : s = 1 ∨ s = -1 := h

lemma x4_parity_spin (p : ℤ × ℤ) : isSpin (sublatticeParity p) := by
  unfold sublatticeParity isSpin
  split_ifs <;> simp

lemma x4_parity_adj (p q : ℤ × ℤ) (h : isAdj p q) :
    sublatticeParity p * sublatticeParity q = -1 := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  unfold sublatticeParity
  unfold isAdj at h
  simp only at h ⊢
  split_ifs <;> omega

lemma x4_parity_adj_q (p q : ℤ × ℤ) (h : isAdj p q) :
    (sublatticeParity p : ℚ) * (sublatticeParity q : ℚ) = -1 := by
  have := x4_parity_adj p q h
  exact_mod_cast this

lemma x4_edge (K k : ℚ) (h1 : k < -2 * K) (h2 : k < 2 * K) (su tu sv tv : ℤ)
    (hsu : isSpin su) (htu : isSpin tu) (hsv : isSpin sv) (htv : isSpin tv) :
    k ≤ edgeEnergy K K k su tu sv tv ∧
        (edgeEnergy K K k su tu sv tv = k ↔ (su * tu) * (sv * tv) = -1) ∧
        ((su * tu) * (sv * tv) = 1 →
          0 < -2 * k - 2 * K ∧
          0 < -2 * k + 2 * K ∧
          (edgeEnergy K K k su tu sv tv - k = -2 * k - 2 * K ∨
           edgeEnergy K K k su tu sv tv - k = -2 * k + 2 * K)) := by
  rcases hsu with rfl | rfl <;> rcases htu with rfl | rfl <;>
    rcases hsv with rfl | rfl <;> rcases htv with rfl | rfl <;>
    simp only [edgeEnergy] <;> push_cast <;> refine ⟨?_, ?_, ?_⟩ <;> norm_num <;>
    first
    | linarith
    | (intro h; linarith)
    | (constructor <;> intros <;> linarith)
    | (refine ⟨by linarith, by linarith, ?_⟩; first | (left; ring1) | (right; ring1))

lemma x4_fs_ge (m : ℕ) (f : Fin m → ℚ) (k : ℚ) (h : ∀ i, k ≤ f i) :
    (m : ℚ) * k ≤ finSumQ m f := by
  induction m with
  | zero => simp [finSumQ]
  | succ m ih =>
    simp only [finSumQ]
    have := ih (fun i => f i.succ) (fun i => h _)
    have := h 0
    push_cast
    linarith

lemma x4_fs_eq (m : ℕ) (f : Fin m → ℚ) (k : ℚ) (h : ∀ i, k ≤ f i) :
    finSumQ m f = (m : ℚ) * k ↔ ∀ i, f i = k := by
  induction m with
  | zero => simp [finSumQ]
  | succ m ih =>
    simp only [finSumQ]
    have hge := x4_fs_ge m (fun i => f i.succ) k (fun i => h _)
    have h0 := h 0
    have ih' := ih (fun i => f i.succ) (fun i => h _)
    rw [Fin.forall_fin_succ]
    push_cast
    constructor
    · intro he
      have e0 : f 0 = k := by linarith
      refine ⟨e0, ih'.1 (by linarith)⟩
    · rintro ⟨e0, er⟩
      have := ih'.2 er
      linarith

lemma x4_part4a (K k : ℚ) (η s : ℤ) (hη : isSpin η) (hs : isSpin s) :
    edgeEnergy K K k 1 η s (-η * s) = k := by
  rcases hη with rfl | rfl <;> rcases hs with rfl | rfl <;> norm_num [edgeEnergy]

lemma x4_part4b (K k : ℚ) (η s : ℤ) (hη : isSpin η) (hs : isSpin s) :
    edgeEnergy K K k (-1) (-η) s (-η * s) = k := by
  rcases hη with rfl | rfl <;> rcases hs with rfl | rfl <;> norm_num [edgeEnergy]

theorem x4_all : type_of% @OMA.S_mo_478936.main := by
  refine ⟨⟨x4_parity_spin, x4_parity_adj, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro K k p q σ τ hpq
    have h := x4_parity_adj_q p q hpq
    simp only [edgeEnergy]
    push_cast
    linear_combination (-(K * (σ p : ℚ) * (σ q : ℚ) + k * (σ p : ℚ) * (σ q : ℚ) * (τ p : ℚ) * (τ q : ℚ))) * h
  · intro K k p q σ τ hpq
    have h := x4_parity_adj_q p q hpq
    simp only [edgeEnergy]
    push_cast
    linear_combination (-(K * (σ p : ℚ) * (σ q : ℚ) + K * (τ p : ℚ) * (τ q : ℚ) +
      k * (σ p : ℚ) * (σ q : ℚ) * (τ p : ℚ) * (τ q : ℚ) *
        ((sublatticeParity p : ℚ) * (sublatticeParity q : ℚ) - 1))) * h
  · intro K k α β hα hβ hK hk
    rintro ⟨h1, h2, h3⟩
    rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl <;> norm_num at h1 h2 h3 <;>
      first | linarith | exact hK (le_antisymm (by linarith) (by linarith))
  · intro K k h1 h2 su tu sv tv hsu htu hsv htv
    exact x4_edge K k h1 h2 su tu sv tv hsu htu hsv htv
  · intro m edges K k h1 h2 hadj
    refine ⟨fun σ τ hσ hτ => ?_, fun σ c hσ hc => ?_⟩
    · have hge : ∀ e : Fin m, k ≤ edgeEnergy K K k (σ (edges e).1) (τ (edges e).1)
          (σ (edges e).2) (τ (edges e).2) := fun e =>
        (x4_edge K k h1 h2 _ _ _ _ (hσ _) (hτ _) (hσ _) (hτ _)).1
      refine ⟨x4_fs_ge m _ k hge, ?_⟩
      unfold hamiltonian
      rw [x4_fs_eq m _ k hge]
      exact forall_congr' fun e =>
        (x4_edge K k h1 h2 _ _ _ _ (hσ _) (hτ _) (hσ _) (hτ _)).2.1
    · have hτ : ∀ p, isSpin (c * sublatticeParity p * σ p) := by
        intro p
        rcases hc with rfl | rfl <;> rcases x4_parity_spin p with h | h <;>
          rcases hσ p with h' | h' <;> rw [h, h'] <;> simp [isSpin]
      have hge : ∀ e : Fin m, k ≤ edgeEnergy K K k (σ (edges e).1)
          (c * sublatticeParity (edges e).1 * σ (edges e).1)
          (σ (edges e).2) (c * sublatticeParity (edges e).2 * σ (edges e).2) := fun e =>
        (x4_edge K k h1 h2 _ _ _ _ (hσ _) (hτ _) (hσ _) (hτ _)).1
      unfold hamiltonian
      rw [x4_fs_eq m _ k hge]
      intro e
      rw [(x4_edge K k h1 h2 _ _ _ _ (hσ _) (hτ _) (hσ _) (hτ _)).2.1]
      have hε := x4_parity_adj _ _ (hadj e)
      have hsq : ∀ s : ℤ, isSpin s → s * s = 1 := by
        intro s hs; rcases hs with rfl | rfl <;> norm_num
      have : σ (edges e).1 * (c * sublatticeParity (edges e).1 * σ (edges e).1) *
          (σ (edges e).2 * (c * sublatticeParity (edges e).2 * σ (edges e).2)) =
          (c * c) * (σ (edges e).1 * σ (edges e).1) * (σ (edges e).2 * σ (edges e).2) *
          (sublatticeParity (edges e).1 * sublatticeParity (edges e).2) := by ring
      rw [this, hε, hsq c hc, hsq _ (hσ _), hsq _ (hσ _)]
      norm_num
  · intro K k ηv s1 s2 s3 s4 hη h1 h2 h3 h4
    rw [x4_part4a K k ηv s1 hη h1, x4_part4a K k ηv s2 hη h2, x4_part4a K k ηv s3 hη h3,
      x4_part4a K k ηv s4 hη h4, x4_part4b K k ηv s1 hη h1, x4_part4b K k ηv s2 hη h2,
      x4_part4b K k ηv s3 hη h3, x4_part4b K k ηv s4 hη h4]
    constructor <;> ring

end OMA.S_mo_478936

theorem OMA.solution : type_of% @OMA.S_mo_478936.main := OMA.S_mo_478936.x4_all
