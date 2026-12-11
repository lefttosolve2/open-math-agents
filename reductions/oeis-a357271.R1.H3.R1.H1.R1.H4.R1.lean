import OMAReductions.R_oeis_a357271_R1_H3_R1_H1_R1
import Mathlib

namespace OMA.R_oeis_a357271_R1_H3_R1_H1_R1_H4_R1

open OMA.S_oeis_a357271
open scoped BigOperators

private lemma isStable_relabelW_aux {n : ℕ} (I : Instance n) (σ μ : Equiv.Perm (Fin n)) :
    IsStable (fun m => σ.trans (I.1 m), fun w => I.2 (σ w)) μ ↔ IsStable I (σ * μ) := by
  constructor
  · intro h m w ⟨hm, hw⟩
    apply h m (σ.symm w)
    refine ⟨?_, ?_⟩
    · simpa [Equiv.Perm.mul_apply] using hm
    · have hinv : (σ * μ).symm w = μ.symm (σ.symm w) := rfl
      simpa [hinv] using hw
  · intro h m w ⟨hm, hw⟩
    apply h m (σ w)
    refine ⟨?_, ?_⟩
    · simpa [Equiv.Perm.mul_apply] using hm
    · have hinv : (σ * μ).symm (σ w) = μ.symm w :=
        (Equiv.symm_apply_eq (σ * μ)).mpr (by simp [Equiv.Perm.mul_apply])
      simpa [hinv] using hw

private lemma perm_eq_of_singleCycle_aux {n : ℕ} {c α : Equiv.Perm (Fin n)}
    (hc1 : ∃ m, c m ≠ m)
    (hc2 : ∀ m₁ m₂, c m₁ ≠ m₁ → c m₂ ≠ m₂ → ∃ k : ℕ, (c ^ k) m₁ = m₂)
    (h_dichot : ∀ m, α m = m ∨ α m = c m) :
    α = 1 ∨ α = c := by
  by_cases h1 : ∃ m, c m ≠ m ∧ α m = c m
  · right
    obtain ⟨m₀, hm₀_c, hm₀_α⟩ := h1
    ext m
    by_cases hcm : c m = m
    · rcases h_dichot m with ha | ha <;> exact congrArg Fin.val (by simp [ha, hcm])
    · obtain ⟨k, hk⟩ := hc2 m₀ m hm₀_c hcm
      subst hk
      apply congrArg Fin.val
      induction k with
      | zero => simpa using hm₀_α
      | succ k ih =>
        have hck : c ((c ^ k) m₀) ≠ (c ^ k) m₀ := fun e =>
          hm₀_c (by
            have h1' : (c ^ (k + 1)) m₀ = (c ^ k) m₀ := by simpa [pow_succ', Equiv.Perm.mul_apply] using e
            have h2' := congrArg (fun x => (c ^ k)⁻¹ x) h1'
            simpa [pow_succ, Equiv.Perm.mul_apply] using h2')
        have hne_prev : (c ^ (k + 1)) m₀ ≠ (c ^ k) m₀ := by
          simpa [pow_succ', Equiv.Perm.mul_apply] using hck
        rcases h_dichot ((c ^ (k + 1)) m₀) with hbad | hgood
        · exfalso
          have hinj : α ((c ^ (k + 1)) m₀) = α ((c ^ k) m₀) := by
            rw [hbad, ih hck, pow_succ', Equiv.Perm.mul_apply]
          exact hne_prev (α.injective hinj)
        · exact hgood
  · left
    push_neg at h1
    ext m
    apply congrArg Fin.val
    by_cases hcm : c m = m
    · rcases h_dichot m with ha | ha <;> simp [ha, hcm]
    · rcases h_dichot m with ha | ha
      · simpa using ha
      · exact absurd ha (h1 m hcm)

private lemma exists_cycle_from_map_aux {n : ℕ} (f : Fin n → Fin n) (D : Finset (Fin n))
    (hD_ne : D.Nonempty) (hD_closed : ∀ m ∈ D, f m ∈ D) (hD_nfix : ∀ m ∈ D, f m ≠ m) :
    ∃ c : Equiv.Perm (Fin n),
      ((∃ m, c m ≠ m) ∧ ∀ m₁ m₂, c m₁ ≠ m₁ → c m₂ ≠ m₂ → ∃ k : ℕ, (c ^ k) m₁ = m₂) ∧
      (∀ m, c m ≠ m → m ∈ D ∧ c m = f m) := by
  classical
  obtain ⟨m₀, hm₀⟩ := hD_ne
  have hmem : ∀ t : ℕ, f^[t] m₀ ∈ D := by
    intro t; induction t with | zero => exact hm₀ | succ t ih => simpa [Function.iterate_succ_apply'] using hD_closed _ ih
  have hex_rep : ∃ j ≤ n, ∃ i < j, f^[i] m₀ = f^[j] m₀ := by
    have hnot : ¬ Function.Injective (fun t : Fin (n + 1) => f^[t.val] m₀) := by
      intro hinj
      have hcard := Fintype.card_le_of_injective _ hinj
      simp at hcard
    rw [Function.Injective] at hnot
    push_neg at hnot
    obtain ⟨t₁, t₂, heq, hne⟩ := hnot
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨t₂.val, Nat.le_of_lt_succ t₂.isLt, t₁.val, hlt, heq⟩
    · exact ⟨t₁.val, Nat.le_of_lt_succ t₁.isLt, t₂.val, hlt, heq.symm⟩
  let P : ℕ → Prop := fun j => ∃ i < j, f^[i] m₀ = f^[j] m₀
  have hP : ∃ j, P j := let ⟨j, _, hi⟩ := hex_rep; ⟨j, hi⟩
  set j₀ := Nat.find hP
  obtain ⟨i₀, hi₀_lt, hi₀_eq⟩ := Nat.find_spec hP
  have hj₀_min : ∀ j < j₀, ¬ P j := fun j hj => Nat.find_min hP hj
  set L := j₀ - i₀
  have hL_ge2 : 2 ≤ L := by
    by_contra hlt
    have hL1 : L = 1 := by omega
    have hj_eq : j₀ = i₀ + 1 := by omega
    rw [show Nat.find hP = j₀ from rfl, hj_eq, Function.iterate_succ_apply'] at hi₀_eq
    exact hD_nfix _ (hmem i₀) hi₀_eq.symm
  have hper_step : ∀ k, f^[i₀ + L + k] m₀ = f^[i₀ + k] m₀ := by
    intro k
    have hj : i₀ + L = j₀ := by omega
    rw [hj, add_comm j₀ k, Function.iterate_add_apply, ← hi₀_eq, ← Function.iterate_add_apply, add_comm k i₀]
  have hper : ∀ t, f^[i₀ + t] m₀ = f^[i₀ + (t % L)] m₀ := by
    intro t
    have hq : ∀ q r, f^[i₀ + q * L + r] m₀ = f^[i₀ + r] m₀ := by
      intro q
      induction q with
      | zero => intro r; simp
      | succ q ih =>
        intro r
        have hadd : i₀ + (q + 1) * L + r = i₀ + L + (q * L + r) := by ring
        rw [hadd, hper_step, ← add_assoc, ih]
    have hdiv : L * (t / L) + t % L = t := Nat.div_add_mod t L
    conv_lhs => rw [← hdiv, mul_comm L (t / L), ← add_assoc, hq]
  let orb : Finset (Fin n) := (Finset.range L).image (fun t => f^[i₀ + t] m₀)
  have horb_inj : ∀ t₁ < L, ∀ t₂ < L, f^[i₀ + t₁] m₀ = f^[i₀ + t₂] m₀ → t₁ = t₂ := by
    have hlt_bad : ∀ a b, a < b → b < L → f^[i₀ + a] m₀ = f^[i₀ + b] m₀ → False :=
      fun a b hab hb heq => hj₀_min (i₀ + b) (by omega) ⟨i₀ + a, by omega, heq⟩
    intro t₁ ht₁ t₂ ht₂ heq
    rcases lt_trichotomy t₁ t₂ with h | rfl | h
    · exact False.elim (hlt_bad t₁ t₂ h ht₂ heq)
    · rfl
    · exact False.elim (hlt_bad t₂ t₁ h ht₁ heq.symm)
  have horb_closed : ∀ m ∈ orb, f m ∈ orb := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨t, ht, rfl⟩
    rw [Finset.mem_range] at ht
    refine Finset.mem_image.mpr ⟨(t + 1) % L, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
    rw [← hper (t + 1), show i₀ + (t + 1) = (i₀ + t) + 1 by ring, Function.iterate_succ_apply']
  have horb_injOn : Set.InjOn (fun m => if m ∈ orb then f m else m) (Finset.univ : Finset (Fin n)) := by
    intro x _ y _ hxy
    by_cases hx : x ∈ orb <;> by_cases hy : y ∈ orb
    · simp only [hx, hy, ↓reduceIte] at hxy
      rcases Finset.mem_image.mp hx with ⟨t₁, ht₁, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨t₂, ht₂, rfl⟩
      rw [Finset.mem_range] at ht₁ ht₂
      have heq1 : f (f^[i₀ + t₁] m₀) = f^[i₀ + ((t₁ + 1) % L)] m₀ := by
        rw [← hper (t₁ + 1), show i₀ + (t₁ + 1) = (i₀ + t₁) + 1 by ring, Function.iterate_succ_apply']
      have heq2 : f (f^[i₀ + t₂] m₀) = f^[i₀ + ((t₂ + 1) % L)] m₀ := by
        rw [← hper (t₂ + 1), show i₀ + (t₂ + 1) = (i₀ + t₂) + 1 by ring, Function.iterate_succ_apply']
      rw [heq1, heq2] at hxy
      have hm_eq := horb_inj ((t₁ + 1) % L) (Nat.mod_lt _ (by omega)) ((t₂ + 1) % L) (Nat.mod_lt _ (by omega)) hxy
      have ht_eq : t₁ = t₂ := by
        by_cases h1 : t₁ + 1 < L <;> by_cases h2 : t₂ + 1 < L
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm_eq; omega
        · have hL2 : t₂ + 1 = L := by omega
          rw [Nat.mod_eq_of_lt h1, hL2, Nat.mod_self] at hm_eq; omega
        · have hL1 : t₁ + 1 = L := by omega
          rw [hL1, Nat.mod_self, Nat.mod_eq_of_lt h2] at hm_eq; omega
        · omega
      rw [ht_eq]
    · simp only [hx, hy, ↓reduceIte] at hxy
      exfalso; exact hy (hxy ▸ horb_closed x hx)
    · simp only [hx, hy, ↓reduceIte] at hxy
      exfalso; exact hx (hxy.symm ▸ horb_closed y hy)
    · simpa [hx, hy] using hxy
  let cmap : Fin n → Fin n := fun m => if m ∈ orb then f m else m
  have hinj : Function.Injective cmap := fun x y h => horb_injOn (Finset.mem_univ x) (Finset.mem_univ y) h
  let c : Equiv.Perm (Fin n) := Equiv.ofBijective cmap (Finite.injective_iff_bijective.mp hinj)
  have hc_pow : ∀ k t, (c ^ k) (f^[i₀ + t] m₀) = f^[i₀ + t + k] m₀ := by
    intro k
    induction k with
    | zero => intro t; simp
    | succ k ih =>
      intro t
      rw [pow_succ', Equiv.Perm.mul_apply, ih t]
      have hmem_t : f^[i₀ + t + k] m₀ ∈ orb := by
        rw [show i₀ + t + k = i₀ + (t + k) by ring, hper]
        exact Finset.mem_image.mpr ⟨(t + k) % L, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), rfl⟩
      show cmap (f^[i₀ + t + k] m₀) = f^[i₀ + t + (k + 1)] m₀
      simp only [cmap, hmem_t, ↓reduceIte, show i₀ + t + (k + 1) = (i₀ + t + k) + 1 by ring, Function.iterate_succ_apply']
  have horb_sub : ∀ m ∈ orb, m ∈ D := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨t, _, rfl⟩
    exact hmem (i₀ + t)
  refine ⟨c, ⟨?_, ?_⟩, ?_⟩
  · refine ⟨f^[i₀] m₀, ?_⟩
    have hm_in : f^[i₀] m₀ ∈ orb := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
    show cmap (f^[i₀] m₀) ≠ f^[i₀] m₀
    simp only [cmap, hm_in, ↓reduceIte]
    exact hD_nfix _ (hmem i₀)
  · intro m₁ m₂ h₁ h₂
    have hm1 : m₁ ∈ orb := by by_contra hno; exact h₁ (by show cmap m₁ = m₁; simp [cmap, hno])
    have hm2 : m₂ ∈ orb := by by_contra hno; exact h₂ (by show cmap m₂ = m₂; simp [cmap, hno])
    rcases Finset.mem_image.mp hm1 with ⟨t₁, ht₁, rfl⟩
    rcases Finset.mem_image.mp hm2 with ⟨t₂, ht₂, rfl⟩
    rw [Finset.mem_range] at ht₁ ht₂
    refine ⟨(t₂ + L - t₁) % L, ?_⟩
    rw [hc_pow]
    rw [show i₀ + t₁ + (t₂ + L - t₁) % L = i₀ + (t₁ + (t₂ + L - t₁) % L) by ring, hper]
    have hmod : (t₁ + (t₂ + L - t₁) % L) % L = t₂ := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsum : t₁ + (t₂ + L - t₁) = t₂ + L := by omega
      rw [hsum, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt ht₂
    rw [hmod]
  · intro m hm
    have hmem_orb : m ∈ orb := by by_contra hno; exact hm (by show cmap m = m; simp [cmap, hno])
    refine ⟨horb_sub m hmem_orb, ?_⟩
    show cmap m = f m
    simp only [cmap, hmem_orb, ↓reduceIte]

private lemma exists_covering_rotation_aux {n : ℕ} (I : Instance n) (μ ν : Equiv.Perm (Fin n))
    (hμ : IsStable I μ) (hν : IsStable I ν) (hne : μ ≠ ν)
    (hle : ∀ m, I.1 m (μ m) ≤ I.1 m (ν m)) :
    ∃ c : Equiv.Perm (Fin n),
      ((∃ m, c m ≠ m) ∧ ∀ m₁ m₂, c m₁ ≠ m₁ → c m₂ ≠ m₂ → ∃ k : ℕ, (c ^ k) m₁ = m₂) ∧
      IsStable I (μ * c) ∧
      (∀ m, I.1 m (μ m) ≤ I.1 m ((μ * c) m)) ∧
      (∀ m, c m ≠ m → I.1 m (μ m) < I.1 m ((μ * c) m)) ∧
      (∀ m, I.1 m ((μ * c) m) ≤ I.1 m (ν m)) ∧
      (∀ α : Equiv.Perm (Fin n), IsStable I α →
        (∀ m, I.1 m (μ m) ≤ I.1 m (α m)) →
        (∀ m, I.1 m (α m) ≤ I.1 m ((μ * c) m)) → α = μ ∨ α = μ * c) := by
  classical
  let D : Finset (Fin n) := Finset.univ.filter (fun m => μ m ≠ ν m)
  have hD_ne : D.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hne
    ext m
    have hm : m ∉ D := by rw [h]; exact Finset.notMem_empty m
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hm
    exact congrArg Fin.val hm
  let S : Fin n → Finset (Fin n) := fun m =>
    Finset.univ.filter (fun w => I.1 m (μ m) < I.1 m w ∧ I.2 w m < I.2 w (μ.symm w))
  have hν_mem : ∀ m ∈ D, ν m ∈ S m := by
    intro m hm
    have hm_ne : μ m ≠ ν m := (Finset.mem_filter.mp hm).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (hle m) (fun e => hm_ne ((I.1 m).injective e)), ?_⟩
    set m' := μ.symm (ν m)
    have hm'_eq : μ m' = ν m := μ.apply_symm_apply (ν m)
    have hmm' : m ≠ m' := fun e => hm_ne ((congrArg μ e).trans hm'_eq)
    have hm'_ne : μ m' ≠ ν m' := fun e => hmm' (ν.injective (hm'_eq.symm.trans e))
    have hlt' : I.1 m' (ν m) < I.1 m' (ν m') := by
      rw [← hm'_eq]; exact lt_of_le_of_ne (hle m') (fun e => hm'_ne ((I.1 m').injective e))
    have hnot : ¬ I.2 (ν m) m' < I.2 (ν m) m := by
      intro hw
      exact hν m' (ν m) ⟨hlt', by simpa using hw⟩
    exact lt_of_le_of_ne (le_of_not_gt hnot) (fun e => hmm'.symm ((I.2 (ν m)).injective e.symm))
  let wstar : Fin n → Fin n := fun m =>
    if hm : m ∈ D then
      Classical.choose (Finset.exists_min_image (S m) (fun w => (I.1 m w).val) ⟨ν m, hν_mem m hm⟩)
    else μ m
  have hwstar_spec : ∀ m (hm : m ∈ D),
      wstar m ∈ S m ∧ ∀ w ∈ S m, I.1 m (wstar m) ≤ I.1 m w := by
    intro m hm
    have h := Classical.choose_spec (Finset.exists_min_image (S m) (fun w => (I.1 m w).val) ⟨ν m, hν_mem m hm⟩)
    simp only [wstar, dif_pos hm]
    exact ⟨h.1, fun w hw => h.2 w hw⟩
  let f : Fin n → Fin n := fun m => μ.symm (wstar m)
  have hf_nfix : ∀ m ∈ D, f m ≠ m := by
    intro m hm heq
    have hw := (Finset.mem_filter.mp (hwstar_spec m hm).1).2.1
    have hmw : μ (f m) = wstar m := μ.apply_symm_apply _
    rw [heq] at hmw
    rw [hmw] at hw
    exact lt_irrefl _ hw
  have hf_closed : ∀ m ∈ D, f m ∈ D := by
    intro m hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro heq_ν
    have hmw : wstar m = ν (f m) := (μ.apply_symm_apply (wstar m)).symm.trans heq_ν
    have hsym_ν : ν.symm (wstar m) = f m := ν.symm_apply_eq.mpr hmw
    have hmem_S := (Finset.mem_filter.mp (hwstar_spec m hm).1).2
    have hmin_ν : I.1 m (wstar m) ≤ I.1 m (ν m) := (hwstar_spec m hm).2 (ν m) (hν_mem m hm)
    have hnot_blk : ¬ I.1 m (wstar m) < I.1 m (ν m) := by
      intro hlt
      exact hν m (wstar m) ⟨hlt, by simpa [hsym_ν] using hmem_S.2⟩
    have heq_w : wstar m = ν m := (I.1 m).injective (le_antisymm hmin_ν (le_of_not_gt hnot_blk))
    have hf_m : f m = m := ν.injective (hmw.symm.trans heq_w)
    exact hf_nfix m hm hf_m
  obtain ⟨c, hc_single, hc_spec⟩ := exists_cycle_from_map_aux f D hD_ne hf_closed hf_nfix
  have hc_wstar : ∀ m, c m ≠ m → m ∈ D ∧ μ (c m) = wstar m := by
    intro m hm
    rcases hc_spec m hm with ⟨hmD, hcf⟩
    exact ⟨hmD, by rw [hcf]; exact μ.apply_symm_apply _⟩
  have h_le : ∀ m, I.1 m (μ m) ≤ I.1 m ((μ * c) m) := by
    intro m
    by_cases hcm : c m = m
    · simp [Equiv.Perm.mul_apply, hcm]
    · obtain ⟨hmD, hμc⟩ := hc_wstar m hcm
      have h1 := (Finset.mem_filter.mp (hwstar_spec m hmD).1).2.1
      rw [Equiv.Perm.mul_apply, hμc]
      exact le_of_lt h1
  have h_lt : ∀ m, c m ≠ m → I.1 m (μ m) < I.1 m ((μ * c) m) := by
    intro m hcm
    obtain ⟨hmD, hμc⟩ := hc_wstar m hcm
    rw [Equiv.Perm.mul_apply, hμc]
    exact (Finset.mem_filter.mp (hwstar_spec m hmD).1).2.1
  have h_le_ν : ∀ m, I.1 m ((μ * c) m) ≤ I.1 m (ν m) := by
    intro m
    by_cases hcm : c m = m
    · simp [Equiv.Perm.mul_apply, hcm, hle m]
    · obtain ⟨hmD, hμc⟩ := hc_wstar m hcm
      rw [Equiv.Perm.mul_apply, hμc]
      exact (hwstar_spec m hmD).2 (ν m) (hν_mem m hmD)
  have h_woman_le : ∀ w, I.2 w ((μ * c).symm w) ≤ I.2 w (μ.symm w) := by
    intro w
    set m' := (μ * c).symm w
    have hw_eq : μ (c m') = w := (μ * c).apply_symm_apply w
    by_cases hcm : c m' = m'
    · have : m' = μ.symm w := (μ.symm_apply_eq.mpr (by simpa [hcm] using hw_eq.symm)).symm
      rw [this]
    · obtain ⟨hmD, hμc⟩ := hc_wstar m' hcm
      have h2 := (Finset.mem_filter.mp (hwstar_spec m' hmD).1).2.2
      rw [hμc] at hw_eq
      rw [← hw_eq]
      exact le_of_lt h2
  have h_stable : IsStable I (μ * c) := by
    intro m w ⟨hm_lt, hw_lt⟩
    have hw_μ : I.2 w m < I.2 w (μ.symm w) := lt_of_lt_of_le hw_lt (h_woman_le w)
    rcases lt_trichotomy (I.1 m w) (I.1 m (μ m)) with hlt | heq | hgt
    · exact hμ m w ⟨hlt, hw_μ⟩
    · have hw_eq : w = μ m := (I.1 m).injective heq
      have hcm : c m ≠ m := fun e => by
        rw [Equiv.Perm.mul_apply, e, ← hw_eq] at hm_lt
        exact lt_irrefl _ hm_lt
      set m0 := c.symm m
      have hm0_ne : c m0 ≠ m0 := fun e => hcm (by have h := congrArg c e; simpa [m0] using h)
      obtain ⟨hm0D, hμc0⟩ := hc_wstar m0 hm0_ne
      have hw_star : wstar m0 = w := by
        rw [← hμc0, hw_eq]; simp [m0]
      have h_blk := (Finset.mem_filter.mp (hwstar_spec m0 hm0D).1).2.2
      rw [hw_star] at h_blk
      have hm_sym : μ.symm w = m := μ.symm_apply_eq.mpr hw_eq
      have hη_sym : (μ * c).symm w = m0 := (μ * c).symm_apply_eq.mpr (by simp [Equiv.Perm.mul_apply, m0, hw_eq])
      rw [hm_sym] at h_blk
      rw [hη_sym] at hw_lt
      exact lt_asymm hw_lt h_blk
    · have hw_in_S : w ∈ S m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hw_μ⟩
      by_cases hcm : c m = m
      · rw [Equiv.Perm.mul_apply, hcm] at hm_lt
        exact lt_asymm hgt hm_lt
      · obtain ⟨hmD, hμc⟩ := hc_wstar m hcm
        rw [Equiv.Perm.mul_apply, hμc] at hm_lt
        exact not_le_of_gt hm_lt ((hwstar_spec m hmD).2 w hw_in_S)
  refine ⟨c, hc_single, h_stable, h_le, h_lt, h_le_ν, ?_⟩
  intro α hα hα_ge hα_le
  have h_dichot : ∀ m, α m = μ m ∨ α m = (μ * c) m := by
    intro m
    by_cases hcm : c m = m
    · left
      have heq : I.1 m (α m) = I.1 m (μ m) :=
        le_antisymm (by simpa [Equiv.Perm.mul_apply, hcm] using hα_le m) (hα_ge m)
      exact (I.1 m).injective heq
    · obtain ⟨hmD, hμc⟩ := hc_wstar m hcm
      by_cases hlt1 : I.1 m (μ m) < I.1 m (α m)
      · right
        have hnot : ¬ I.1 m (α m) < I.1 m ((μ * c) m) := by
          intro hlt2
          set w := α m
          have hw_not_S : w ∉ S m := fun hmem =>
            not_le_of_gt (by simpa [Equiv.Perm.mul_apply, hμc] using hlt2) ((hwstar_spec m hmD).2 w hmem)
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hw_not_S
          have hw_le : I.2 w (μ.symm w) ≤ I.2 w m := hw_not_S hlt1
          set m' := μ.symm w
          have hm'_w : μ m' = w := μ.apply_symm_apply w
          have hm'_ne : m' ≠ m := fun e => by
            have : w = μ m := by rw [← e, hm'_w]
            rw [this] at hlt1; exact lt_irrefl _ hlt1
          have h_α_m' : α m' ≠ μ m' := fun e => by
            have : α m' = α m := by rw [e, hm'_w]
            exact hm'_ne (α.injective this)
          have hlt_m' : I.1 m' (μ m') < I.1 m' (α m') :=
            lt_of_le_of_ne (hα_ge m') (fun e => h_α_m' ((I.1 m').injective e).symm)
          have hw_lt' : I.2 w m' < I.2 w m :=
            lt_of_le_of_ne hw_le (fun e => hm'_ne ((I.2 w).injective e))
          exact hα m' w ⟨by rw [← hm'_w]; exact hlt_m',
            by simpa [w, α.symm_apply_apply m] using hw_lt'⟩
        exact (I.1 m).injective (le_antisymm (hα_le m) (le_of_not_gt hnot))
      · left; exact (I.1 m).injective (le_antisymm (le_of_not_gt hlt1) (hα_ge m))
  have h_dichot' : ∀ m, (μ⁻¹ * α) m = m ∨ (μ⁻¹ * α) m = c m := by
    intro m
    rcases h_dichot m with h1 | h2
    · left; simp [Equiv.Perm.mul_apply, h1]
    · right; simp [Equiv.Perm.mul_apply] at h2 ⊢; rw [h2]; simp
  rcases perm_eq_of_singleCycle_aux hc_single.1 hc_single.2 h_dichot' with h1 | h2
  · left; exact (inv_mul_eq_one.mp h1).symm
  · right; exact inv_mul_eq_iff_eq_mul.mp h2

def H1 : Prop :=
  let rw := fun (J : Instance 6) (s : Equiv.Perm (Fin 6)) => (fun m => s.trans (J.1 m), fun w => J.2 (s w))
  let cv := fun (J : Instance 6) (c : Equiv.Perm (Fin 6)) => c ≠ 1 ∧ IsStable J c ∧ (∀ m, J.1 m m ≤ J.1 m (c m)) ∧ (∀ m, c m ≠ m → J.1 m m < J.1 m (c m)) ∧ (∀ a : Equiv.Perm (Fin 6), IsStable J a → (∀ m, J.1 m m ≤ J.1 m (a m)) → (∀ m, J.1 m (a m) ≤ J.1 m (c m)) → a = 1 ∨ a = c) ∧ ((∃ m, c m ≠ m) ∧ ∀ x y : Fin 6, c x ≠ x → c y ≠ y → ∃ k : ℕ, (c ^ k) x = y)
  let b := fun (x k : Nat) => (x >>> k) % 2 == 1
  let pop := fun (m : Nat) => (List.range 6).foldl (fun s i => if b m i then s + 1 else s) 0
  let cm := fun (c : Equiv.Perm (Fin 6)) => (List.range 6).foldl (fun s i => if c (Fin.ofNat 6 i) == Fin.ofNat 6 i then s else s + 2 ^ i) 0
  let sv := fun (v : Nat) (c : Equiv.Perm (Fin 6)) => (List.range 36).foldl (fun s k => if k / 6 == k % 6 || b v ((k / 6) * 6 + (c (Fin.ofNat 6 (k % 6))).val) then s + 2 ^ k else s) 0
  let sc := fun (t : List (Nat × Nat)) (m : Nat) => (63 ^^^ m, 1) :: t.flatMap fun p => if p.1 &&& m == m then [(p.1 &&& (63 ^^^ m), p.2), p] else [(p.1 &&& (63 ^^^ m), p.2)]
  let rp := fun (v r : Nat) => pop ((v >>> (r * 6)) &&& 63)
  let cp := fun (v w : Nat) => (List.range 6).foldl (fun s r => if b v (r * 6 + w) then s + 1 else s) 0
  let iv := fun (v : Nat) (t : List (Nat × Nat)) => (List.range 6).foldl (fun s r => let x := rp v r + 8 * cp v r + 64 * (List.range 6).foldl (fun q w => if b v (r * 6 + w) then q + rp v w else q) 0; s + x * x * x) 0 + t.foldl (fun s p => s + p.2 * (pop p.1 + 1) ^ 3) 0
  ∀ I : Instance 6, IsStable I 1 → (∀ a, IsStable I a → ∀ m, I.1 m m ≤ I.1 m (a m)) →
    (∃ z c1, IsStable I z ∧ (∀ a, IsStable I a → ∀ m, I.1 m (a m) ≤ I.1 m (z m)) ∧ cv I c1 ∧
      (Finset.univ.filter fun m : Fin 6 => c1 m ≠ m).card = 6 ∧
      (1 = c1⁻¹ * z ∨ ∃ c2, cv (rw I c1) c2 ∧ (iv (sv (sv 0x810204081 c1) c2) (sc (sc [] (cm c1)) (cm c2)) % 10007) % 2 = 0)) →
    numStable I ≤ 48

def H2 : Prop :=
  let rw := fun (J : Instance 6) (s : Equiv.Perm (Fin 6)) => (fun m => s.trans (J.1 m), fun w => J.2 (s w))
  let cv := fun (J : Instance 6) (c : Equiv.Perm (Fin 6)) => c ≠ 1 ∧ IsStable J c ∧ (∀ m, J.1 m m ≤ J.1 m (c m)) ∧ (∀ m, c m ≠ m → J.1 m m < J.1 m (c m)) ∧ (∀ a : Equiv.Perm (Fin 6), IsStable J a → (∀ m, J.1 m m ≤ J.1 m (a m)) → (∀ m, J.1 m (a m) ≤ J.1 m (c m)) → a = 1 ∨ a = c) ∧ ((∃ m, c m ≠ m) ∧ ∀ x y : Fin 6, c x ≠ x → c y ≠ y → ∃ k : ℕ, (c ^ k) x = y)
  let b := fun (x k : Nat) => (x >>> k) % 2 == 1
  let pop := fun (m : Nat) => (List.range 6).foldl (fun s i => if b m i then s + 1 else s) 0
  let cm := fun (c : Equiv.Perm (Fin 6)) => (List.range 6).foldl (fun s i => if c (Fin.ofNat 6 i) == Fin.ofNat 6 i then s else s + 2 ^ i) 0
  let sv := fun (v : Nat) (c : Equiv.Perm (Fin 6)) => (List.range 36).foldl (fun s k => if k / 6 == k % 6 || b v ((k / 6) * 6 + (c (Fin.ofNat 6 (k % 6))).val) then s + 2 ^ k else s) 0
  let sc := fun (t : List (Nat × Nat)) (m : Nat) => (63 ^^^ m, 1) :: t.flatMap fun p => if p.1 &&& m == m then [(p.1 &&& (63 ^^^ m), p.2), p] else [(p.1 &&& (63 ^^^ m), p.2)]
  let rp := fun (v r : Nat) => pop ((v >>> (r * 6)) &&& 63)
  let cp := fun (v w : Nat) => (List.range 6).foldl (fun s r => if b v (r * 6 + w) then s + 1 else s) 0
  let iv := fun (v : Nat) (t : List (Nat × Nat)) => (List.range 6).foldl (fun s r => let x := rp v r + 8 * cp v r + 64 * (List.range 6).foldl (fun q w => if b v (r * 6 + w) then q + rp v w else q) 0; s + x * x * x) 0 + t.foldl (fun s p => s + p.2 * (pop p.1 + 1) ^ 3) 0
  ∀ I : Instance 6, IsStable I 1 → (∀ a, IsStable I a → ∀ m, I.1 m m ≤ I.1 m (a m)) →
    (∃ z c1, IsStable I z ∧ (∀ a, IsStable I a → ∀ m, I.1 m (a m) ≤ I.1 m (z m)) ∧ cv I c1 ∧
      (Finset.univ.filter fun m : Fin 6 => c1 m ≠ m).card = 6 ∧
      (∃ c2, cv (rw I c1) c2 ∧ (iv (sv (sv 0x810204081 c1) c2) (sc (sc [] (cm c1)) (cm c2)) % 10007) % 2 = 1)) →
    numStable I ≤ 48

def H3 : Prop :=
  let rw := fun (J : Instance 6) (s : Equiv.Perm (Fin 6)) => (fun m => s.trans (J.1 m), fun w => J.2 (s w))
  let cv := fun (J : Instance 6) (c : Equiv.Perm (Fin 6)) => c ≠ 1 ∧ IsStable J c ∧ (∀ m, J.1 m m ≤ J.1 m (c m)) ∧ (∀ m, c m ≠ m → J.1 m m < J.1 m (c m)) ∧ (∀ a : Equiv.Perm (Fin 6), IsStable J a → (∀ m, J.1 m m ≤ J.1 m (a m)) → (∀ m, J.1 m (a m) ≤ J.1 m (c m)) → a = 1 ∨ a = c) ∧ ((∃ m, c m ≠ m) ∧ ∀ x y : Fin 6, c x ≠ x → c y ≠ y → ∃ k : ℕ, (c ^ k) x = y)
  let b := fun (x k : Nat) => (x >>> k) % 2 == 1
  let pop := fun (m : Nat) => (List.range 6).foldl (fun s i => if b m i then s + 1 else s) 0
  let cm := fun (c : Equiv.Perm (Fin 6)) => (List.range 6).foldl (fun s i => if c (Fin.ofNat 6 i) == Fin.ofNat 6 i then s else s + 2 ^ i) 0
  let sv := fun (v : Nat) (c : Equiv.Perm (Fin 6)) => (List.range 36).foldl (fun s k => if k / 6 == k % 6 || b v ((k / 6) * 6 + (c (Fin.ofNat 6 (k % 6))).val) then s + 2 ^ k else s) 0
  let sc := fun (t : List (Nat × Nat)) (m : Nat) => (63 ^^^ m, 1) :: t.flatMap fun p => if p.1 &&& m == m then [(p.1 &&& (63 ^^^ m), p.2), p] else [(p.1 &&& (63 ^^^ m), p.2)]
  let rp := fun (v r : Nat) => pop ((v >>> (r * 6)) &&& 63)
  let cp := fun (v w : Nat) => (List.range 6).foldl (fun s r => if b v (r * 6 + w) then s + 1 else s) 0
  let iv := fun (v : Nat) (t : List (Nat × Nat)) => (List.range 6).foldl (fun s r => let x := rp v r + 8 * cp v r + 64 * (List.range 6).foldl (fun q w => if b v (r * 6 + w) then q + rp v w else q) 0; s + x * x * x) 0 + t.foldl (fun s p => s + p.2 * (pop p.1 + 1) ^ 3) 0
  ∀ I : Instance 6, IsStable I 1 → (∀ a, IsStable I a → ∀ m, I.1 m m ≤ I.1 m (a m)) →
    (∃ z c1, IsStable I z ∧ (∀ a, IsStable I a → ∀ m, I.1 m (a m) ≤ I.1 m (z m)) ∧ cv I c1 ∧
      (Finset.univ.filter fun m : Fin 6 => c1 m ≠ m).card = 5 ∧
      (1 = c1⁻¹ * z ∨ ∃ c2, cv (rw I c1) c2 ∧ (iv (sv (sv 0x810204081 c1) c2) (sc (sc [] (cm c1)) (cm c2)) % 10007) % 2 = 0)) →
    numStable I ≤ 48

def H4 : Prop :=
  let rw := fun (J : Instance 6) (s : Equiv.Perm (Fin 6)) => (fun m => s.trans (J.1 m), fun w => J.2 (s w))
  let cv := fun (J : Instance 6) (c : Equiv.Perm (Fin 6)) => c ≠ 1 ∧ IsStable J c ∧ (∀ m, J.1 m m ≤ J.1 m (c m)) ∧ (∀ m, c m ≠ m → J.1 m m < J.1 m (c m)) ∧ (∀ a : Equiv.Perm (Fin 6), IsStable J a → (∀ m, J.1 m m ≤ J.1 m (a m)) → (∀ m, J.1 m (a m) ≤ J.1 m (c m)) → a = 1 ∨ a = c) ∧ ((∃ m, c m ≠ m) ∧ ∀ x y : Fin 6, c x ≠ x → c y ≠ y → ∃ k : ℕ, (c ^ k) x = y)
  let b := fun (x k : Nat) => (x >>> k) % 2 == 1
  let pop := fun (m : Nat) => (List.range 6).foldl (fun s i => if b m i then s + 1 else s) 0
  let cm := fun (c : Equiv.Perm (Fin 6)) => (List.range 6).foldl (fun s i => if c (Fin.ofNat 6 i) == Fin.ofNat 6 i then s else s + 2 ^ i) 0
  let sv := fun (v : Nat) (c : Equiv.Perm (Fin 6)) => (List.range 36).foldl (fun s k => if k / 6 == k % 6 || b v ((k / 6) * 6 + (c (Fin.ofNat 6 (k % 6))).val) then s + 2 ^ k else s) 0
  let sc := fun (t : List (Nat × Nat)) (m : Nat) => (63 ^^^ m, 1) :: t.flatMap fun p => if p.1 &&& m == m then [(p.1 &&& (63 ^^^ m), p.2), p] else [(p.1 &&& (63 ^^^ m), p.2)]
  let rp := fun (v r : Nat) => pop ((v >>> (r * 6)) &&& 63)
  let cp := fun (v w : Nat) => (List.range 6).foldl (fun s r => if b v (r * 6 + w) then s + 1 else s) 0
  let iv := fun (v : Nat) (t : List (Nat × Nat)) => (List.range 6).foldl (fun s r => let x := rp v r + 8 * cp v r + 64 * (List.range 6).foldl (fun q w => if b v (r * 6 + w) then q + rp v w else q) 0; s + x * x * x) 0 + t.foldl (fun s p => s + p.2 * (pop p.1 + 1) ^ 3) 0
  ∀ I : Instance 6, IsStable I 1 → (∀ a, IsStable I a → ∀ m, I.1 m m ≤ I.1 m (a m)) →
    (∃ z c1, IsStable I z ∧ (∀ a, IsStable I a → ∀ m, I.1 m (a m) ≤ I.1 m (z m)) ∧ cv I c1 ∧
      (Finset.univ.filter fun m : Fin 6 => c1 m ≠ m).card = 5 ∧
      (∃ c2, cv (rw I c1) c2 ∧ (iv (sv (sv 0x810204081 c1) c2) (sc (sc [] (cm c1)) (cm c2)) % 10007) % 2 = 1)) →
    numStable I ≤ 48

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a357271_R1_H3_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 I h1s hmin ⟨μz, hzs, hmax⟩ ⟨c₁, hc1_ne, hc1_stab, hc1_le, hc1_lt, hc1_cov, hc1_sc, hc1_card⟩
  have hle6 : (Finset.univ.filter fun m : Fin 6 => c₁ m ≠ m).card ≤ 6 :=
    le_trans (Finset.card_filter_le _ _) (by simp)
  have h56 : (Finset.univ.filter fun m : Fin 6 => c₁ m ≠ m).card = 6 ∨
      (Finset.univ.filter fun m : Fin 6 => c₁ m ≠ m).card = 5 := by omega
  let I₁ : Instance 6 := (fun m => c₁.trans (I.1 m), fun w => I.2 (c₁ w))
  have h1_I1 : IsStable I₁ 1 := (isStable_relabelW_aux I c₁ 1).mpr (by simpa using hc1_stab)
  have hz_I1 : IsStable I₁ (c₁⁻¹ * μz) := (isStable_relabelW_aux I c₁ (c₁⁻¹ * μz)).mpr (by simpa using hzs)
  have hle_I1 : ∀ m : Fin 6, I₁.1 m ((1 : Equiv.Perm (Fin 6)) m) ≤ I₁.1 m ((c₁⁻¹ * μz) m) := by
    intro m
    have := hmax c₁ hc1_stab m
    simpa [I₁, Equiv.Perm.mul_apply] using this
  rcases h56 with hc6 | hc5
  · by_cases hz : (1 : Equiv.Perm (Fin 6)) = c₁⁻¹ * μz
    · exact h1 I h1s hmin ⟨μz, c₁, hzs, hmax, ⟨hc1_ne, hc1_stab, hc1_le, hc1_lt, hc1_cov, hc1_sc⟩, hc6, Or.inl hz⟩
    · obtain ⟨c₂, hc2_sc, hc2_stab, hc2_le, hc2_lt, hc2_le_z, hc2_cov⟩ :=
        exists_covering_rotation_aux I₁ 1 (c₁⁻¹ * μz) h1_I1 hz_I1 hz hle_I1
      have hc2_ne : c₂ ≠ 1 := fun e => by obtain ⟨m, hm⟩ := hc2_sc.1; exact hm (by rw [e]; rfl)
      have hc2_cov' : ∀ a : Equiv.Perm (Fin 6), IsStable I₁ a →
          (∀ m, I₁.1 m m ≤ I₁.1 m (a m)) → (∀ m, I₁.1 m (a m) ≤ I₁.1 m (c₂ m)) → a = 1 ∨ a = c₂ := by
        intro a ha ha1 ha2; simpa using hc2_cov a ha ha1 ha2
      have hmod2 : ∀ x : Nat, (x % 10007) % 2 = 0 ∨ (x % 10007) % 2 = 1 := fun x => Nat.mod_two_eq_zero_or_one _
      rcases hmod2 _ with hm0 | hm1
      · exact h1 I h1s hmin ⟨μz, c₁, hzs, hmax, ⟨hc1_ne, hc1_stab, hc1_le, hc1_lt, hc1_cov, hc1_sc⟩, hc6,
          Or.inr ⟨c₂, ⟨hc2_ne, by simpa [I₁] using hc2_stab, by simpa [I₁] using hc2_le, by simpa [I₁] using hc2_lt, hc2_cov', hc2_sc⟩, hm0⟩⟩
      · exact h2 I h1s hmin ⟨μz, c₁, hzs, hmax, ⟨hc1_ne, hc1_stab, hc1_le, hc1_lt, hc1_cov, hc1_sc⟩, hc6,
          ⟨c₂, ⟨hc2_ne, by simpa [I₁] using hc2_stab, by simpa [I₁] using hc2_le, by simpa [I₁] using hc2_lt, hc2_cov', hc2_sc⟩, hm1⟩⟩
  · by_cases hz : (1 : Equiv.Perm (Fin 6)) = c₁⁻¹ * μz
    · exact h3 I h1s hmin ⟨μz, c₁, hzs, hmax, ⟨hc1_ne, hc1_stab, hc1_le, hc1_lt, hc1_cov, hc1_sc⟩, hc5, Or.inl hz⟩
    · obtain ⟨c₂, hc2_sc, hc2_stab, hc2_le, hc2_lt, hc2_le_z, hc2_cov⟩ :=
        exists_covering_rotation_aux I₁ 1 (c₁⁻¹ * μz) h1_I1 hz_I1 hz hle_I1
      have hc2_ne : c₂ ≠ 1 := fun e => by obtain ⟨m, hm⟩ := hc2_sc.1; exact hm (by rw [e]; rfl)
      have hc2_cov' : ∀ a : Equiv.Perm (Fin 6), IsStable I₁ a →
          (∀ m, I₁.1 m m ≤ I₁.1 m (a m)) → (∀ m, I₁.1 m (a m) ≤ I₁.1 m (c₂ m)) → a = 1 ∨ a = c₂ := by
        intro a ha ha1 ha2; simpa using hc2_cov a ha ha1 ha2
      have hmod2 : ∀ x : Nat, (x % 10007) % 2 = 0 ∨ (x % 10007) % 2 = 1 := fun x => Nat.mod_two_eq_zero_or_one _
      rcases hmod2 _ with hm0 | hm1
      · exact h3 I h1s hmin ⟨μz, c₁, hzs, hmax, ⟨hc1_ne, hc1_stab, hc1_le, hc1_lt, hc1_cov, hc1_sc⟩, hc5,
          Or.inr ⟨c₂, ⟨hc2_ne, by simpa [I₁] using hc2_stab, by simpa [I₁] using hc2_le, by simpa [I₁] using hc2_lt, hc2_cov', hc2_sc⟩, hm0⟩⟩
      · exact h4 I h1s hmin ⟨μz, c₁, hzs, hmax, ⟨hc1_ne, hc1_stab, hc1_le, hc1_lt, hc1_cov, hc1_sc⟩, hc5,
          ⟨c₂, ⟨hc2_ne, by simpa [I₁] using hc2_stab, by simpa [I₁] using hc2_le, by simpa [I₁] using hc2_lt, hc2_cov', hc2_sc⟩, hm1⟩⟩

end OMA.R_oeis_a357271_R1_H3_R1_H1_R1_H4_R1
