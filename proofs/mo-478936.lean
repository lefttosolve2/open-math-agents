import OMAStatements.S_mo_478936

namespace OMA.P_mo_478936

open OMA.S_mo_478936

private lemma isSpin_sq {s : ℤ} (hs : isSpin s) : s * s = 1 := by
  rcases hs with rfl | rfl <;> rfl

private lemma isSpin_mul {a b : ℤ} (ha : isSpin a) (hb : isSpin b) : isSpin (a * b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · left; rfl
  · right; rfl
  · right; rfl
  · left; rfl

private lemma sublatticeParity_isSpin (p : ℤ × ℤ) : isSpin (sublatticeParity p) := by
  unfold sublatticeParity
  by_cases h : (p.1 + p.2) % 2 = 0
  · left; simp [h]
  · right; simp [h]

private lemma sublatticeParity_adj (p q : ℤ × ℤ) (hadj : isAdj p q) :
    sublatticeParity p * sublatticeParity q = -1 := by
  unfold sublatticeParity
  have hsum : (q.1 + q.2) = (p.1 + p.2) + 1 ∨ (q.1 + q.2) = (p.1 + p.2) - 1 := by
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; omega
    · right; omega
    · left; omega
    · right; omega
  by_cases hp : (p.1 + p.2) % 2 = 0
  · have hq : ¬ (q.1 + q.2) % 2 = 0 := by rcases hsum with h | h <;> omega
    simp [hp, hq]
  · have hq : (q.1 + q.2) % 2 = 0 := by rcases hsum with h | h <;> omega
    simp [hp, hq]

private lemma part1_proof :
    (∀ p : ℤ × ℤ, isSpin (sublatticeParity p)) ∧
    (∀ p q : ℤ × ℤ, isAdj p q → sublatticeParity p * sublatticeParity q = -1) ∧
    (∀ (K k : ℚ) (p q : ℤ × ℤ) (σ τ : ℤ × ℤ → ℤ),
      isAdj p q →
      edgeEnergy K K k (sublatticeParity p * σ p) (τ p)
        (sublatticeParity q * σ q) (τ q) =
      edgeEnergy (-K) K (-k) (σ p) (τ p) (σ q) (τ q)) ∧
    (∀ (K k : ℚ) (p q : ℤ × ℤ) (σ τ : ℤ × ℤ → ℤ),
      isAdj p q →
      edgeEnergy K K k (sublatticeParity p * σ p) (sublatticeParity p * τ p)
        (sublatticeParity q * σ q) (sublatticeParity q * τ q) =
      edgeEnergy (-K) (-K) k (σ p) (τ p) (σ q) (τ q)) ∧
    (∀ (K k : ℚ) (α β : ℤ),
      isSpin α → isSpin β → K ≠ 0 → k < 0 →
      ¬ (0 ≤ (α : ℚ) * K ∧ 0 ≤ (β : ℚ) * K ∧ 0 ≤ (α : ℚ) * (β : ℚ) * k)) := by
  refine ⟨sublatticeParity_isSpin, sublatticeParity_adj, ?_, ?_, ?_⟩
  · intro K k p q σ τ hadj
    have hpar : ((sublatticeParity p : ℚ) * (sublatticeParity q : ℚ)) = -1 := by
      have h := sublatticeParity_adj p q hadj
      exact_mod_cast h
    unfold edgeEnergy
    push_cast
    calc -(K * ((sublatticeParity p : ℚ) * (σ p : ℚ)) * ((sublatticeParity q : ℚ) * (σ q : ℚ)) +
           K * (τ p : ℚ) * (τ q : ℚ) +
           k * ((sublatticeParity p : ℚ) * (σ p : ℚ)) * ((sublatticeParity q : ℚ) * (σ q : ℚ)) *
             (τ p : ℚ) * (τ q : ℚ))
        = -(K * ((sublatticeParity p : ℚ) * (sublatticeParity q : ℚ)) * (σ p : ℚ) * (σ q : ℚ) +
            K * (τ p : ℚ) * (τ q : ℚ) +
            k * ((sublatticeParity p : ℚ) * (sublatticeParity q : ℚ)) *
              (σ p : ℚ) * (σ q : ℚ) * (τ p : ℚ) * (τ q : ℚ)) := by ring
      _ = -(K * (-1) * (σ p : ℚ) * (σ q : ℚ) +
            K * (τ p : ℚ) * (τ q : ℚ) +
            k * (-1) * (σ p : ℚ) * (σ q : ℚ) * (τ p : ℚ) * (τ q : ℚ)) := by rw [hpar]
      _ = -(-K * (σ p : ℚ) * (σ q : ℚ) +
            K * (τ p : ℚ) * (τ q : ℚ) +
            -k * (σ p : ℚ) * (σ q : ℚ) * (τ p : ℚ) * (τ q : ℚ)) := by ring
  · intro K k p q σ τ hadj
    have hpar : ((sublatticeParity p : ℚ) * (sublatticeParity q : ℚ)) = -1 := by
      have h := sublatticeParity_adj p q hadj
      exact_mod_cast h
    unfold edgeEnergy
    push_cast
    calc -(K * ((sublatticeParity p : ℚ) * (σ p : ℚ)) * ((sublatticeParity q : ℚ) * (σ q : ℚ)) +
           K * ((sublatticeParity p : ℚ) * (τ p : ℚ)) * ((sublatticeParity q : ℚ) * (τ q : ℚ)) +
           k * ((sublatticeParity p : ℚ) * (σ p : ℚ)) * ((sublatticeParity q : ℚ) * (σ q : ℚ)) *
             ((sublatticeParity p : ℚ) * (τ p : ℚ)) * ((sublatticeParity q : ℚ) * (τ q : ℚ)))
        = -(K * ((sublatticeParity p : ℚ) * (sublatticeParity q : ℚ)) * (σ p : ℚ) * (σ q : ℚ) +
            K * ((sublatticeParity p : ℚ) * (sublatticeParity q : ℚ)) * (τ p : ℚ) * (τ q : ℚ) +
            k * (((sublatticeParity p : ℚ) * (sublatticeParity q : ℚ)) *
                 ((sublatticeParity p : ℚ) * (sublatticeParity q : ℚ))) *
              (σ p : ℚ) * (σ q : ℚ) * (τ p : ℚ) * (τ q : ℚ)) := by ring
      _ = -(K * (-1) * (σ p : ℚ) * (σ q : ℚ) +
            K * (-1) * (τ p : ℚ) * (τ q : ℚ) +
            k * ((-1) * (-1)) * (σ p : ℚ) * (σ q : ℚ) * (τ p : ℚ) * (τ q : ℚ)) := by rw [hpar]
      _ = -(-K * (σ p : ℚ) * (σ q : ℚ) +
            -K * (τ p : ℚ) * (τ q : ℚ) +
            k * (σ p : ℚ) * (σ q : ℚ) * (τ p : ℚ) * (τ q : ℚ)) := by ring
  · intro K k α β hα hβ hK hk ⟨h1, h2, h3⟩
    rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl
    · have hk_ge : 0 ≤ k := by
        calc (0 : ℚ) ≤ ((1 : ℤ) : ℚ) * ((1 : ℤ) : ℚ) * k := h3
          _ = k := by push_cast; ring
      exact not_lt.mpr hk_ge hk
    · have hK_ge : 0 ≤ K := by
        calc (0 : ℚ) ≤ ((1 : ℤ) : ℚ) * K := h1
          _ = K := by push_cast; ring
      have hK_le : K ≤ 0 := by
        have hneg : 0 ≤ -K := by
          calc (0 : ℚ) ≤ ((-1 : ℤ) : ℚ) * K := h2
            _ = -K := by push_cast; ring
        have h := add_le_add (le_refl K) hneg
        calc K = K + 0 := by ring
          _ ≤ K + -K := h
          _ = 0 := by ring
      exact hK (le_antisymm hK_le hK_ge)
    · have hK_ge : 0 ≤ K := by
        calc (0 : ℚ) ≤ ((1 : ℤ) : ℚ) * K := h2
          _ = K := by push_cast; ring
      have hK_le : K ≤ 0 := by
        have hneg : 0 ≤ -K := by
          calc (0 : ℚ) ≤ ((-1 : ℤ) : ℚ) * K := h1
            _ = -K := by push_cast; ring
        have h := add_le_add (le_refl K) hneg
        calc K = K + 0 := by ring
          _ ≤ K + -K := h
          _ = 0 := by ring
      exact hK (le_antisymm hK_le hK_ge)
    · have hk_ge : 0 ≤ k := by
        calc (0 : ℚ) ≤ ((-1 : ℤ) : ℚ) * ((-1 : ℤ) : ℚ) * k := h3
          _ = k := by push_cast; ring
      exact not_lt.mpr hk_ge hk

private lemma gap_pos_of_regime {K k : ℚ} (hk1 : k < -2 * K) (hk2 : k < 2 * K) :
    0 < -2 * k - 2 * K ∧ 0 < -2 * k + 2 * K := by
  have hk0 : k < 0 := by
    have h2k : k + k < -2 * K + 2 * K := add_lt_add hk1 hk2
    have h2k0 : 2 * k < 0 := by
      calc 2 * k = k + k := by ring
        _ < -2 * K + 2 * K := h2k
        _ = 0 := by ring
    by_contra h
    have hge : 0 ≤ k := not_lt.mp h
    have h2ge : 0 ≤ 2 * k := by
      calc (0 : ℚ) = 0 + 0 := by ring
        _ ≤ k + k := add_le_add hge hge
        _ = 2 * k := by ring
    exact not_lt.mpr h2ge h2k0
  constructor
  · have hsum : k + k < -2 * K + 0 := add_lt_add hk1 hk0
    have hsub : 0 < (-2 * K + 0) - (k + k) := sub_pos.mpr hsum
    calc (0 : ℚ) < (-2 * K + 0) - (k + k) := hsub
      _ = -2 * k - 2 * K := by ring
  · have hsum : k + k < 2 * K + 0 := add_lt_add hk2 hk0
    have hsub : 0 < (2 * K + 0) - (k + k) := sub_pos.mpr hsum
    calc (0 : ℚ) < (2 * K + 0) - (k + k) := hsub
      _ = -2 * k + 2 * K := by ring

private lemma part2_proof :
    ∀ (K k : ℚ), k < -2 * K → k < 2 * K →
      ∀ su tu sv tv : ℤ,
        isSpin su → isSpin tu → isSpin sv → isSpin tv →
        k ≤ edgeEnergy K K k su tu sv tv ∧
        (edgeEnergy K K k su tu sv tv = k ↔ (su * tu) * (sv * tv) = -1) ∧
        ((su * tu) * (sv * tv) = 1 →
          0 < -2 * k - 2 * K ∧
          0 < -2 * k + 2 * K ∧
          (edgeEnergy K K k su tu sv tv - k = -2 * k - 2 * K ∨
           edgeEnergy K K k su tu sv tv - k = -2 * k + 2 * K)) := by
  intro K k hk1 hk2 su tu sv tv hsu htu hsv htv
  obtain ⟨hgap1, hgap2⟩ := gap_pos_of_regime hk1 hk2
  have hs : isSpin (su * sv) := isSpin_mul hsu hsv
  have ht : isSpin (tu * tv) := isSpin_mul htu htv
  have he_eq : edgeEnergy K K k su tu sv tv =
      -(K * ((su * sv : ℤ) : ℚ) + K * ((tu * tv : ℤ) : ℚ) +
        k * ((su * sv : ℤ) : ℚ) * ((tu * tv : ℤ) : ℚ)) := by
    unfold edgeEnergy; push_cast; ring
  have hp_eq : (su * tu) * (sv * tv) = (su * sv) * (tu * tv) := by ring
  rw [he_eq, hp_eq]
  rcases hs with hs1 | hsm1 <;> rcases ht with ht1 | htm1
  · rw [hs1, ht1]
    push_cast
    have hdiff : -(K * 1 + K * 1 + k * 1 * 1) - k = -2 * k - 2 * K := by ring
    refine ⟨?_, ?_, ?_⟩
    · have hlt : k < -(K * 1 + K * 1 + k * 1 * 1) := by
        have hpos : 0 < -(K * 1 + K * 1 + k * 1 * 1) - k := by rw [hdiff]; exact hgap1
        exact sub_pos.mp hpos
      exact le_of_lt hlt
    · constructor
      · intro heq
        have h0 : -2 * k - 2 * K = 0 := by rw [← hdiff, heq]; ring
        exact absurd h0 (ne_of_gt hgap1)
      · intro h; exact absurd h (by decide)
    · intro _
      exact ⟨hgap1, hgap2, Or.inl hdiff⟩
  · rw [hs1, htm1]
    push_cast
    have heq : -(K * 1 + K * -1 + k * 1 * -1) = k := by ring
    refine ⟨le_of_eq heq.symm, ⟨fun _ => trivial, fun _ => heq⟩, fun h => absurd h (by decide)⟩
  · rw [hsm1, ht1]
    push_cast
    have heq : -(K * -1 + K * 1 + k * -1 * 1) = k := by ring
    refine ⟨le_of_eq heq.symm, ⟨fun _ => trivial, fun _ => heq⟩, fun h => absurd h (by decide)⟩
  · rw [hsm1, htm1]
    push_cast
    have hdiff : -(K * -1 + K * -1 + k * -1 * -1) - k = -2 * k + 2 * K := by ring
    refine ⟨?_, ?_, ?_⟩
    · have hlt : k < -(K * -1 + K * -1 + k * -1 * -1) := by
        have hpos : 0 < -(K * -1 + K * -1 + k * -1 * -1) - k := by rw [hdiff]; exact hgap2
        exact sub_pos.mp hpos
      exact le_of_lt hlt
    · constructor
      · intro heq
        have h0 : -2 * k + 2 * K = 0 := by rw [← hdiff, heq]; ring
        exact absurd h0 (ne_of_gt hgap2)
      · intro h; exact absurd h (by decide)
    · intro _
      exact ⟨hgap1, hgap2, Or.inr hdiff⟩

private lemma finSumQ_ge_const : ∀ (m : ℕ) (k : ℚ) (f : Fin m → ℚ),
    (∀ e, k ≤ f e) → (m : ℚ) * k ≤ finSumQ m f
  | 0, k, _, _ => by unfold finSumQ; push_cast; rw [zero_mul]
  | m + 1, k, f, hf => by
      unfold finSumQ
      have ih := finSumQ_ge_const m k (fun i => f i.succ) (fun i => hf i.succ)
      have hsum : k + (m : ℚ) * k ≤ f 0 + finSumQ m (fun i => f i.succ) :=
        add_le_add (hf 0) ih
      have hcast : ((m + 1 : ℕ) : ℚ) * k = k + (m : ℚ) * k := by push_cast; ring
      rw [hcast]
      exact hsum

private lemma finSumQ_eq_const_iff : ∀ (m : ℕ) (k : ℚ) (f : Fin m → ℚ),
    (∀ e, k ≤ f e) → (finSumQ m f = (m : ℚ) * k ↔ ∀ e, f e = k)
  | 0, k, _, _ => by
      unfold finSumQ
      push_cast
      constructor
      · intro _ e; exact Fin.elim0 e
      · intro _; ring
  | m + 1, k, f, hf => by
      unfold finSumQ
      have ih := finSumQ_eq_const_iff m k (fun i => f i.succ) (fun i => hf i.succ)
      have hge := finSumQ_ge_const m k (fun i => f i.succ) (fun i => hf i.succ)
      have hcast : ((m + 1 : ℕ) : ℚ) * k = k + (m : ℚ) * k := by push_cast; ring
      constructor
      · intro heq
        rw [hcast] at heq
        have hf0_le : f 0 ≤ k := by
          have h1 : f 0 + (m : ℚ) * k ≤ f 0 + finSumQ m (fun i => f i.succ) :=
            add_le_add (le_refl (f 0)) hge
          rw [heq] at h1
          exact le_of_add_le_add_right h1
        have hf0 : f 0 = k := le_antisymm hf0_le (hf 0)
        have htail : finSumQ m (fun i => f i.succ) = (m : ℚ) * k := by
          calc finSumQ m (fun i => f i.succ)
              = (f 0 + finSumQ m (fun i => f i.succ)) - f 0 := by ring
            _ = (k + (m : ℚ) * k) - k := by rw [heq, hf0]
            _ = (m : ℚ) * k := by ring
        have hrest := ih.mp htail
        intro e
        refine Fin.cases hf0 hrest e
      · intro hall
        rw [hall 0, ih.mpr (fun i => hall i.succ), hcast]

private lemma part3_proof :
    ∀ (m : ℕ) (edges : Fin m → (ℤ × ℤ) × (ℤ × ℤ)) (K k : ℚ),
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
  intro m edges K k hk1 hk2 hadj
  have hmain : ∀ σ τ : ℤ × ℤ → ℤ,
      (∀ p, isSpin (σ p)) → (∀ p, isSpin (τ p)) →
      (m : ℚ) * k ≤ hamiltonian m edges K K k σ τ ∧
      (hamiltonian m edges K K k σ τ = (m : ℚ) * k ↔
        ∀ e : Fin m, (σ (edges e).1 * τ (edges e).1) *
          (σ (edges e).2 * τ (edges e).2) = -1) := by
    intro σ τ hσ hτ
    have hle : ∀ e : Fin m,
        k ≤ edgeEnergy K K k (σ (edges e).1) (τ (edges e).1)
          (σ (edges e).2) (τ (edges e).2) := fun e =>
      (part2_proof K k hk1 hk2 _ _ _ _
        (hσ (edges e).1) (hτ (edges e).1) (hσ (edges e).2) (hτ (edges e).2)).1
    unfold hamiltonian
    refine ⟨finSumQ_ge_const m k _ hle, ?_⟩
    rw [finSumQ_eq_const_iff m k _ hle]
    constructor <;> intro h e
    · exact ((part2_proof K k hk1 hk2 _ _ _ _
        (hσ (edges e).1) (hτ (edges e).1) (hσ (edges e).2) (hτ (edges e).2)).2.1).mp (h e)
    · exact ((part2_proof K k hk1 hk2 _ _ _ _
        (hσ (edges e).1) (hτ (edges e).1) (hσ (edges e).2) (hτ (edges e).2)).2.1).mpr (h e)
  refine ⟨hmain, ?_⟩
  intro σ c hσ hc
  let τ : ℤ × ℤ → ℤ := fun p => c * sublatticeParity p * σ p
  have hτ : ∀ p, isSpin (τ p) := fun p =>
    isSpin_mul (isSpin_mul hc (sublatticeParity_isSpin p)) (hσ p)
  exact (hmain σ τ hσ hτ).2.mpr (by
    intro e
    have hsu2 : σ (edges e).1 * σ (edges e).1 = 1 := isSpin_sq (hσ (edges e).1)
    have hsv2 : σ (edges e).2 * σ (edges e).2 = 1 := isSpin_sq (hσ (edges e).2)
    have hc2 : c * c = 1 := isSpin_sq hc
    have hpar : sublatticeParity (edges e).1 * sublatticeParity (edges e).2 = -1 :=
      sublatticeParity_adj _ _ (hadj e)
    show (σ (edges e).1 * (c * sublatticeParity (edges e).1 * σ (edges e).1)) *
         (σ (edges e).2 * (c * sublatticeParity (edges e).2 * σ (edges e).2)) = -1
    calc (σ (edges e).1 * (c * sublatticeParity (edges e).1 * σ (edges e).1)) *
         (σ (edges e).2 * (c * sublatticeParity (edges e).2 * σ (edges e).2))
        = (σ (edges e).1 * σ (edges e).1) * (σ (edges e).2 * σ (edges e).2) *
          (c * c) * (sublatticeParity (edges e).1 * sublatticeParity (edges e).2) := by ring
      _ = 1 * 1 * 1 * (-1) := by rw [hsu2, hsv2, hc2, hpar]
      _ = -1 := by ring)

private lemma local_edge_pos (K k : ℚ) (ηv s : ℤ) (hη : isSpin ηv) (hs : isSpin s) :
    edgeEnergy K K k 1 ηv s (-ηv * s) = k := by
  have hη2 : (ηv : ℚ) * (ηv : ℚ) = 1 := by exact_mod_cast isSpin_sq hη
  have hs2 : (s : ℚ) * (s : ℚ) = 1 := by exact_mod_cast isSpin_sq hs
  unfold edgeEnergy
  push_cast
  calc -(K * 1 * (s : ℚ) + K * (ηv : ℚ) * (-(ηv : ℚ) * (s : ℚ)) +
         k * 1 * (s : ℚ) * (ηv : ℚ) * (-(ηv : ℚ) * (s : ℚ)))
      = -(K * (s : ℚ) - K * ((ηv : ℚ) * (ηv : ℚ)) * (s : ℚ) -
          k * ((s : ℚ) * (s : ℚ)) * ((ηv : ℚ) * (ηv : ℚ))) := by ring
    _ = -(K * (s : ℚ) - K * 1 * (s : ℚ) - k * 1 * 1) := by rw [hη2, hs2]
    _ = k := by ring

private lemma local_edge_neg (K k : ℚ) (ηv s : ℤ) (hη : isSpin ηv) (hs : isSpin s) :
    edgeEnergy K K k (-1) (-ηv) s (-ηv * s) = k := by
  have hη2 : (ηv : ℚ) * (ηv : ℚ) = 1 := by exact_mod_cast isSpin_sq hη
  have hs2 : (s : ℚ) * (s : ℚ) = 1 := by exact_mod_cast isSpin_sq hs
  unfold edgeEnergy
  push_cast
  calc -(K * -1 * (s : ℚ) + K * -(ηv : ℚ) * (-(ηv : ℚ) * (s : ℚ)) +
         k * -1 * (s : ℚ) * -(ηv : ℚ) * (-(ηv : ℚ) * (s : ℚ)))
      = -(-K * (s : ℚ) + K * ((ηv : ℚ) * (ηv : ℚ)) * (s : ℚ) -
          k * ((s : ℚ) * (s : ℚ)) * ((ηv : ℚ) * (ηv : ℚ))) := by ring
    _ = -(-K * (s : ℚ) + K * 1 * (s : ℚ) - k * 1 * 1) := by rw [hη2, hs2]
    _ = k := by ring

private lemma part4_proof :
    ∀ (K k : ℚ) (ηv s1 s2 s3 s4 : ℤ),
      isSpin ηv → isSpin s1 → isSpin s2 → isSpin s3 → isSpin s4 →
      edgeEnergy K K k 1 ηv s1 (-ηv * s1) +
        edgeEnergy K K k 1 ηv s2 (-ηv * s2) +
        edgeEnergy K K k 1 ηv s3 (-ηv * s3) +
        edgeEnergy K K k 1 ηv s4 (-ηv * s4) = 4 * k ∧
      edgeEnergy K K k (-1) (-ηv) s1 (-ηv * s1) +
        edgeEnergy K K k (-1) (-ηv) s2 (-ηv * s2) +
        edgeEnergy K K k (-1) (-ηv) s3 (-ηv * s3) +
        edgeEnergy K K k (-1) (-ηv) s4 (-ηv * s4) = 4 * k := by
  intro K k ηv s1 s2 s3 s4 hη hs1 hs2 hs3 hs4
  constructor
  · rw [local_edge_pos K k ηv s1 hη hs1, local_edge_pos K k ηv s2 hη hs2,
        local_edge_pos K k ηv s3 hη hs3, local_edge_pos K k ηv s4 hη hs4]
    ring
  · rw [local_edge_neg K k ηv s1 hη hs1, local_edge_neg K k ηv s2 hη hs2,
        local_edge_neg K k ηv s3 hη hs3, local_edge_neg K k ηv s4 hη hs4]
    ring

end OMA.P_mo_478936

theorem OMA.solution : type_of% @OMA.S_mo_478936.main :=
  ⟨OMA.P_mo_478936.part1_proof, OMA.P_mo_478936.part2_proof,
   OMA.P_mo_478936.part3_proof, OMA.P_mo_478936.part4_proof⟩
