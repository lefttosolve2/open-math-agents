import OMAStatements.S_mo_159358

/-!
# Proof of MathOverflow 159358: On restriction to centralizers of all elements in group cohomology

We prove all three parts of `OMA.S_mo_159358.main`:
1. Inner automorphism invariance of integral group cohomology via an explicit prism chain homotopy
   on `groupCohomology.inhomogeneousCochains (trivRep H)`.
2. `G`-equivariance of `resAll`, vanishing kernel via evaluation at `g = 1`, and the canonical
   split short exact sequence `0 → H^k(G, ℤ) → (∏_g H^k(Z_G(g), ℤ))^G → (∏_{g≠1} H^k(Z_G(g), ℤ))^G → 0`.
3. Bijectivity of transversal evaluation for both the full invariant target and the cokernel.
-/

namespace OMA.P_mo_159358

open CategoryTheory OMA.S_mo_159358

/-! ## Section 1: Functoriality helpers & Inner automorphism invariance -/

private lemma trivCohomMap_id (H : Type) [Group H] (k : ℕ) :
    trivCohomMap (MonoidHom.id H) k = 𝟙 _ :=
  groupCohomology.map_id (B := trivRep H) k

private lemma trivCohomMap_comp {H K L : Type} [Group H] [Group K] [Group L]
    (f : K →* L) (g : H →* K) (k : ℕ) :
    trivCohomMap (f.comp g) k = trivCohomMap f k ≫ trivCohomMap g k :=
  groupCohomology.map_comp f g (trivResHom f) (trivResHom g) k

private lemma trivCohomMap_congr {H K : Type} [Group H] [Group K]
    {f₁ f₂ : H →* K} (h : f₁ = f₂) (k : ℕ) :
    trivCohomMap f₁ k = trivCohomMap f₂ k := by
  subst h; rfl

/-- The inhomogeneous prism insertion `τ_j(g) = (g_0, ..., g_{j-1}, h⁻¹, h g_j h⁻¹, ..., h g_{n-1} h⁻¹)`. -/
private def prismInsert {H : Type} [Group H] (h : H) {n : ℕ}
    (j : Fin (n + 1)) (g : Fin n → H) : Fin (n + 1) → H :=
  fun r =>
    if hr : (r : ℕ) < (j : ℕ) then g ⟨r.1, by omega⟩
    else if heq : (r : ℕ) = (j : ℕ) then h⁻¹
    else h * g ⟨r.1 - 1, by have := r.2; omega⟩ * h⁻¹

private lemma prismInsert_zero_succ {H : Type} [Group H] (h : H) {n : ℕ} (g : Fin (n + 1) → H) :
    prismInsert h (0 : Fin (n + 2)) g ∘ Fin.succ = fun r => h * g r * h⁻¹ := by
  funext r
  simp [prismInsert]

private lemma prismInsert_succ_succ {H : Type} [Group H] (h : H) {n : ℕ}
    (j : Fin (n + 1)) (g : Fin (n + 1) → H) :
    prismInsert h j.succ g ∘ Fin.succ = prismInsert h j (g ∘ Fin.succ) := by
  funext r
  simp only [Function.comp_apply, prismInsert, Fin.val_succ]
  by_cases h1 : r.1 < j.1
  · have h1' : r.1 + 1 < j.1 + 1 := by omega
    simp [h1, h1']
  · by_cases h2 : r.1 = j.1
    · simp [h2]
    · have h1' : ¬(r.1 + 1 < j.1 + 1) := by omega
      have h2' : r.1 + 1 ≠ j.1 + 1 := by omega
      simp only [h1, h1', h2, h2', ↓reduceDIte]
      have hidx : (⟨r.1 + 1 - 1, by omega⟩ : Fin (n + 1)) = (⟨r.1 - 1, by omega⟩ : Fin n).succ := by
        ext; simp; omega
      rw [hidx]

private lemma contractNth_val {α : Type*} {n : ℕ} (i : Fin (n + 1)) (op : α → α → α)
    (u : Fin (n + 1) → α) (r : Fin n) :
    Fin.contractNth i op u r =
      if hr : (r : ℕ) < (i : ℕ) then u ⟨r.1, by omega⟩
      else if heq : (r : ℕ) = (i : ℕ) then op (u ⟨r.1, by omega⟩) (u ⟨r.1 + 1, by omega⟩)
      else u ⟨r.1 + 1, by omega⟩ := by
  unfold Fin.contractNth
  by_cases hr : (r : ℕ) < (i : ℕ)
  · simp [hr]; rfl
  · by_cases heq : (r : ℕ) = (i : ℕ)
    · rw [if_neg hr, dif_neg hr, if_pos heq, dif_pos heq]; rfl
    · simp [hr, heq]; rfl

private lemma contractNth_prismInsert_lt {H : Type} [Group H] (h : H) {n : ℕ}
    (j i : Fin (n + 1)) (hij : i.1 < j.1) (g : Fin (n + 1) → H) :
    Fin.contractNth i.castSucc (· * ·) (prismInsert h j.succ g) =
      prismInsert h j (Fin.contractNth i (· * ·) g) := by
  funext r
  rw [contractNth_val]
  simp only [prismInsert, Fin.val_castSucc, Fin.val_succ]
  by_cases hri : r.1 < i.1
  · have hrj : r.1 < j.1 := by omega
    have hrj1 : r.1 < j.1 + 1 := by omega
    rw [dif_pos hri, dif_pos hrj, dif_pos hrj1, contractNth_val, dif_pos hri]
  · by_cases hrieq : r.1 = i.1
    · have hrj : r.1 < j.1 := by omega
      have hrj1 : r.1 < j.1 + 1 := by omega
      have hr1j1 : r.1 + 1 < j.1 + 1 := by omega
      rw [dif_neg hri, dif_pos hrieq, dif_pos hrj, dif_pos hrj1, dif_pos hr1j1,
        contractNth_val, dif_neg hri, dif_pos hrieq]
    · rw [dif_neg hri, dif_neg hrieq]
      by_cases hrj : r.1 < j.1
      · have hr1j1 : r.1 + 1 < j.1 + 1 := by omega
        rw [dif_pos hrj, dif_pos hr1j1, contractNth_val, dif_neg hri, dif_neg hrieq]
      · by_cases hrjeq : r.1 = j.1
        · have h1 : ¬(r.1 + 1 < j.1 + 1) := by omega
          have h2 : r.1 + 1 = j.1 + 1 := by omega
          rw [dif_neg hrj, dif_pos hrjeq, dif_neg h1, dif_pos h2]
        · have h1 : ¬(r.1 + 1 < j.1 + 1) := by omega
          have h2 : r.1 + 1 ≠ j.1 + 1 := by omega
          rw [dif_neg hrj, dif_neg hrjeq, dif_neg h1, dif_neg h2]
          have hgt : ¬(r.1 - 1 < i.1) := by omega
          have hne : r.1 - 1 ≠ i.1 := by omega
          rw [contractNth_val, dif_neg hgt, dif_neg hne]
          have hidx : (⟨r.1 + 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨r.1 - 1 + 1, by omega⟩ := by
            ext; simp; omega
          rw [hidx]

private lemma contractNth_prismInsert_gt {H : Type} [Group H] (h : H) {n : ℕ}
    (j i : Fin (n + 1)) (hji : j.1 ≤ i.1) (g : Fin (n + 1) → H) :
    Fin.contractNth i.succ (· * ·) (prismInsert h j.castSucc g) =
      prismInsert h j (Fin.contractNth i (· * ·) g) := by
  funext r
  rw [contractNth_val]
  simp only [prismInsert, Fin.val_castSucc, Fin.val_succ]
  by_cases hrj : r.1 < j.1
  · have hri : r.1 < i.1 := by omega
    have hri1 : r.1 < i.1 + 1 := by omega
    rw [dif_pos hri1, dif_pos hrj, dif_pos hrj, contractNth_val, dif_pos hri]
  · by_cases hrjeq : r.1 = j.1
    · have hri1 : r.1 < i.1 + 1 := by omega
      rw [dif_pos hri1, dif_neg hrj, dif_pos hrjeq, dif_neg hrj, dif_pos hrjeq]
    · by_cases hri1 : r.1 < i.1 + 1
      · have hri : r.1 - 1 < i.1 := by omega
        rw [dif_pos hri1, dif_neg hrj, dif_neg hrjeq, dif_neg hrj, dif_neg hrjeq,
          contractNth_val, dif_pos hri]
      · by_cases hri1eq : r.1 = i.1 + 1
        · have h3 : ¬(r.1 + 1 < j.1) := by omega
          have h4 : r.1 + 1 ≠ j.1 := by omega
          have hri : ¬(r.1 - 1 < i.1) := by omega
          have hrieq : r.1 - 1 = i.1 := by omega
          rw [dif_neg hri1, dif_pos hri1eq, dif_neg hrj, dif_neg hrjeq, dif_neg h3, dif_neg h4,
            dif_neg hrj, dif_neg hrjeq, contractNth_val, dif_neg hri, dif_pos hrieq]
          have hidx : (⟨r.1 + 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨r.1 - 1 + 1, by omega⟩ := by
            ext; simp; omega
          rw [hidx]
          group
        · have h3 : ¬(r.1 + 1 < j.1) := by omega
          have h4 : r.1 + 1 ≠ j.1 := by omega
          have hri : ¬(r.1 - 1 < i.1) := by omega
          have hrieq : r.1 - 1 ≠ i.1 := by omega
          rw [dif_neg hri1, dif_neg hri1eq, dif_neg h3, dif_neg h4,
            dif_neg hrj, dif_neg hrjeq, contractNth_val, dif_neg hri, dif_neg hrieq]
          have hidx : (⟨r.1 + 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨r.1 - 1 + 1, by omega⟩ := by
            ext; simp; omega
          rw [hidx]

private lemma contractNth_prismInsert_diag {H : Type} [Group H] (h : H) {n : ℕ}
    (j : Fin (n + 1)) (g : Fin (n + 1) → H) :
    Fin.contractNth j.castSucc (· * ·) (prismInsert h j.castSucc g) =
      Fin.contractNth j.castSucc (· * ·) (prismInsert h j.succ g) := by
  funext r
  rw [contractNth_val, contractNth_val]
  simp only [prismInsert, Fin.val_castSucc, Fin.val_succ]
  by_cases hrj : r.1 < j.1
  · have hrj1 : r.1 < j.1 + 1 := by omega
    rw [dif_pos hrj, dif_pos hrj, dif_pos hrj, dif_pos hrj1]
  · by_cases hrjeq : r.1 = j.1
    · have h1 : ¬(r.1 + 1 < j.1) := by omega
      have h2 : r.1 + 1 ≠ j.1 := by omega
      have h3 : r.1 < j.1 + 1 := by omega
      have h4 : ¬(r.1 + 1 < j.1 + 1) := by omega
      have h5 : r.1 + 1 = j.1 + 1 := by omega
      rw [dif_neg hrj, dif_pos hrjeq, dif_neg hrj, dif_pos hrjeq, dif_neg h1, dif_neg h2,
        dif_neg hrj, dif_pos hrjeq, dif_pos h3, dif_neg h4, dif_pos h5]
      have hidx : (⟨r.1 + 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨r.1, by omega⟩ := by
        ext; simp
      rw [hidx]
      group
    · have h1 : ¬(r.1 + 1 < j.1) := by omega
      have h2 : r.1 + 1 ≠ j.1 := by omega
      have h3 : ¬(r.1 + 1 < j.1 + 1) := by omega
      have h4 : r.1 + 1 ≠ j.1 + 1 := by omega
      rw [dif_neg hrj, dif_neg hrjeq, dif_neg h1, dif_neg h2,
        dif_neg hrj, dif_neg hrjeq, dif_neg h3, dif_neg h4]

private lemma contractNth_prismInsert_last {H : Type} [Group H] (h : H) {n : ℕ}
    (g : Fin (n + 1) → H) :
    Fin.contractNth (Fin.last (n + 1)) (· * ·) (prismInsert h (Fin.last (n + 1)) g) = g := by
  funext r
  rw [contractNth_val]
  have hlt : r.1 < (Fin.last (n + 1) : ℕ) := by simp; omega
  rw [dif_pos hlt]
  simp only [prismInsert, Fin.val_last, dif_pos r.2]

/-- The prism chain homotopy map `C^{n+1}(H, ℤ) ⟶ C^n(H, ℤ)`. -/
private def prismHomStep (H : Type) [Group H] (h : H) (n : ℕ) :
    ModuleCat.of ℤ ((Fin (n + 1) → H) → trivRep H) ⟶
      ModuleCat.of ℤ ((Fin n → H) → trivRep H) :=
  ModuleCat.ofHom
  { toFun f g := ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) * f (prismInsert h j g)
    map_add' f₁ f₂ := by
      funext g
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' r f := by
      funext g
      simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring }

private lemma prism_double_sum {n : ℕ} (F : Fin (n + 2) → Fin (n + 2) → ℤ)
    (G : Fin (n + 1) → Fin (n + 1) → ℤ)
    (hdiag : ∀ j : Fin (n + 1), F j.castSucc j.castSucc + F j.succ j.castSucc = 0)
    (hlt : ∀ j i : Fin (n + 1), i.1 < j.1 → F j.succ i.castSucc = -G j i)
    (hge : ∀ j i : Fin (n + 1), j.1 ≤ i.1 → F j.castSucc i.succ = -G j i) :
    (∑ j : Fin (n + 2), ∑ i : Fin (n + 2), F j i) =
      F (Fin.last (n + 1)) (Fin.last (n + 1)) - ∑ j : Fin (n + 1), ∑ i : Fin (n + 1), G j i := by
  -- Split each inner sum at `i = j.castSucc` (for `j < last`) or `i = last`
  have hinner_cast : ∀ j : Fin (n + 1),
      (∑ i : Fin (n + 2), F j.castSucc i) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.1 < j.1), F j.castSucc i.castSucc) +
        F j.castSucc j.castSucc +
        (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => j.1 ≤ i.1), F j.castSucc i.succ) := by
    intro j
    rw [Fin.sum_univ_castSucc]
    have hsplit : (∑ i : Fin (n + 1), F j.castSucc i.castSucc) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.1 < j.1), F j.castSucc i.castSucc) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => ¬(i.1 < j.1)), F j.castSucc i.castSucc) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    have htail :
        (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => ¬(i.1 < j.1)), F j.castSucc i.castSucc) +
          F j.castSucc (Fin.last (n + 1)) =
        F j.castSucc j.castSucc +
          (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => j.1 ≤ i.1), F j.castSucc i.succ) := by
      have hjmem : j ∈ Finset.univ.filter (fun i : Fin (n + 1) => ¬(i.1 < j.1)) := by simp
      rw [← Finset.add_sum_erase _ _ hjmem, add_assoc]
      congr 1
      have hlast : Fin.last n ∈ Finset.univ.filter (fun i : Fin (n + 1) => j.1 ≤ i.1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last]
        omega
      rw [← Finset.add_sum_erase _ _ hlast, add_comm]
      have hlast_eq : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
      rw [hlast_eq]
      congr 1
      refine Finset.sum_bij (fun (i : Fin (n + 1)) hi => ⟨i.1 - 1, by
          have := (Finset.mem_erase.mp hi)
          have := (Finset.mem_filter.mp this.2).2
          omega⟩) ?_ ?_ ?_ ?_
      · intro i hi
        rcases Finset.mem_erase.mp hi with ⟨hne, hfilt⟩
        have hle : j.1 ≤ i.1 := by have := (Finset.mem_filter.mp hfilt).2; omega
        have hgt : j.1 < i.1 := lt_of_le_of_ne hle (fun heq => hne (Fin.ext heq.symm))
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, by omega⟩
        intro hc
        have hval := congrArg Fin.val hc
        simp at hval
        omega
      · intro i₁ hi₁ i₂ hi₂ heq
        rcases Finset.mem_erase.mp hi₁ with ⟨hne₁, hfilt₁⟩
        rcases Finset.mem_erase.mp hi₂ with ⟨hne₂, hfilt₂⟩
        have h1 : j.1 < i₁.1 := by
          have := (Finset.mem_filter.mp hfilt₁).2
          exact lt_of_le_of_ne (by omega) (fun h => hne₁ (Fin.ext h.symm))
        have h2 : j.1 < i₂.1 := by
          have := (Finset.mem_filter.mp hfilt₂).2
          exact lt_of_le_of_ne (by omega) (fun h => hne₂ (Fin.ext h.symm))
        have hval := congrArg Fin.val heq
        simp at hval
        exact Fin.ext (by omega)
      · intro b hb
        rcases Finset.mem_erase.mp hb with ⟨hne, hfilt⟩
        have hle : j.1 ≤ b.1 := (Finset.mem_filter.mp hfilt).2
        have hltb : b.1 < n := by
          have := b.2
          have hne' : b.1 ≠ n := fun hc => hne (Fin.ext (by simpa using hc))
          omega
        refine ⟨⟨b.1 + 1, by omega⟩, ?_, by ext; simp⟩
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, by omega⟩
        intro hc
        have hval := congrArg Fin.val hc
        simp at hval
        omega
      · intro i hi
        rcases Finset.mem_erase.mp hi with ⟨hne, hfilt⟩
        have hgt : j.1 < i.1 := by
          have := (Finset.mem_filter.mp hfilt).2
          exact lt_of_le_of_ne (by omega) (fun h => hne (Fin.ext h.symm))
        congr 1
        ext; simp; omega
    linarith
  -- Now re-index the outer sum: separate `j = last` and use `hinner_cast` for `j.castSucc`
  -- Actually even simpler: split `j = 0` vs `j = j'.succ` for the `i < j` part!
  have hsum_cast : (∑ j : Fin (n + 2), ∑ i : Fin (n + 2), F j i) =
      (∑ j : Fin (n + 1), ∑ i : Fin (n + 2), F j.castSucc i) +
      (∑ i : Fin (n + 2), F (Fin.last (n + 1)) i) :=
    Fin.sum_univ_castSucc _
  rw [hsum_cast]
  have hlast_inner : (∑ i : Fin (n + 2), F (Fin.last (n + 1)) i) =
      (∑ i : Fin (n + 1), F (Fin.last (n + 1)) i.castSucc) +
        F (Fin.last (n + 1)) (Fin.last (n + 1)) :=
    Fin.sum_univ_castSucc _
  rw [hlast_inner]
  have hcast_rewrite : (∑ j : Fin (n + 1), ∑ i : Fin (n + 2), F j.castSucc i) =
      (∑ j : Fin (n + 1),
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.1 < j.1), F j.castSucc i.castSucc) +
      (∑ j : Fin (n + 1), F j.castSucc j.castSucc) +
      (∑ j : Fin (n + 1),
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => j.1 ≤ i.1), F j.castSucc i.succ) := by
    simp_rw [hinner_cast, Finset.sum_add_distrib]
  rw [hcast_rewrite]
  -- Shift the first sum (over `j : Fin (n + 1)` with `i < j`) + `j = last` into `j' : Fin (n + 1)` with `F j'.succ`
  have hshift :
      (∑ j : Fin (n + 1),
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.1 < j.1), F j.castSucc i.castSucc) +
      (∑ i : Fin (n + 1), F (Fin.last (n + 1)) i.castSucc) =
      (∑ j : Fin (n + 1),
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.1 ≤ j.1), F j.succ i.castSucc) := by
    have h0 : (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.1 < (0 : Fin (n + 1)).1),
        F (0 : Fin (n + 1)).castSucc i.castSucc) = 0 := by simp
    have h_lhs : (∑ j : Fin (n + 1),
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.1 < j.1), F j.castSucc i.castSucc) =
        ∑ j : Fin n,
          ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.1 < j.succ.1),
            F j.succ.castSucc i.castSucc := by
      rw [Fin.sum_univ_succ, h0, zero_add]
    rw [h_lhs]
    rw [Fin.sum_univ_castSucc (f := fun j : Fin (n + 1) =>
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.1 ≤ j.1), F j.succ i.castSucc)]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hfilt : Finset.univ.filter (fun i : Fin (n + 1) => i.1 < j.succ.1) =
          Finset.univ.filter (fun i : Fin (n + 1) => i.1 ≤ j.castSucc.1) := by
        ext i; simp
      rw [hfilt]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hjj : j.succ.castSucc = j.castSucc.succ := by ext; simp
      rw [hjj]
    · have hfilt : Finset.univ.filter (fun i : Fin (n + 1) => i.1 ≤ (Fin.last n).1) = Finset.univ := by
        ext i; simp; omega
      rw [hfilt]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hlast : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
      rw [hlast]
  -- Split `i ≤ j` into `i < j` and `i = j`
  have hle_split : (∑ j : Fin (n + 1),
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.1 ≤ j.1), F j.succ i.castSucc) =
      (∑ j : Fin (n + 1),
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.1 < j.1), F j.succ i.castSucc) +
      (∑ j : Fin (n + 1), F j.succ j.castSucc) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hjmem : j ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.1 ≤ j.1) := by simp
    rw [← Finset.add_sum_erase _ _ hjmem, add_comm]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, hle⟩
      exact lt_of_le_of_ne hle (fun hc => hne (Fin.ext hc))
    · intro hlt'
      exact ⟨fun hc => by omega, by omega⟩
  -- Combine `hlt` and `hge` into `- ∑ j, ∑ i, G j i`
  have hG_eq :
      (∑ j : Fin (n + 1),
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.1 < j.1), F j.succ i.castSucc) +
      (∑ j : Fin (n + 1),
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => j.1 ≤ i.1), F j.castSucc i.succ) =
      - ∑ j : Fin (n + 1), ∑ i : Fin (n + 1), G j i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (n + 1) => i.1 < j.1)
      (fun i => G j i)]
    rw [neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => hlt j i (Finset.mem_filter.mp hi).2
    · have hfilt : Finset.univ.filter (fun i : Fin (n + 1) => j.1 ≤ i.1) =
          Finset.univ.filter (fun i : Fin (n + 1) => ¬(i.1 < j.1)) := by
        ext i; simp
      rw [hfilt]
      refine Finset.sum_congr rfl fun i hi => hge j i (by have := (Finset.mem_filter.mp hi).2; omega)
  have hdiag_sum : (∑ j : Fin (n + 1), F j.castSucc j.castSucc) +
      (∑ j : Fin (n + 1), F j.succ j.castSucc) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ => hdiag j
  linarith

private noncomputable def conjHomotopy (H : Type) [Group H] (h : H) :
    Homotopy
      (groupCohomology.cochainsMap (MulAut.conj h).toMonoidHom
        (trivResHom (MulAut.conj h).toMonoidHom))
      (𝟙 (groupCohomology.inhomogeneousCochains (trivRep H))) where
  hom i j := if hij : j + 1 = i then
    eqToHom (by subst hij; rfl) ≫ prismHomStep H h j
  else 0
  zero i j hrel := by
    change ¬(j + 1 = i) at hrel
    rw [dif_neg hrel]
  comm i := by
    cases i with
    | zero =>
      rw [Homotopy.prevD_zero_cochainComplex, add_zero, Homotopy.dNext_cochainComplex]
      simp only [↓reduceDIte, eqToHom_refl, Category.id_comp, CochainComplex.of_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro f
      funext g
      simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply,
        HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]
      change f ((MulAut.conj h).toMonoidHom ∘ g) =
        (prismHomStep H h 0).hom ((inhomogeneousCochains.d (trivRep H) 0).hom f) g + f g
      have hzero : (prismHomStep H h 0).hom ((inhomogeneousCochains.d (trivRep H) 0).hom f) g = 0 := by
        simp only [prismHomStep, ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk,
          inhomogeneousCochains.d_hom_apply]
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [Fin.sum_univ_one]
        change (-1 : ℤ) ^ (x : ℕ) *
          (f (fun i => prismInsert h x g i.succ) +
            (-1 : ℤ) ^ ((0 : Fin 1).1 + 1) •
              f (Fin.contractNth (0 : Fin 1) (· * ·) (prismInsert h x g))) = 0
        have heq1 : (fun i : Fin 0 => prismInsert h x g i.succ) =
            Fin.contractNth (0 : Fin 1) (· * ·) (prismInsert h x g) := by
          funext r; exact Fin.elim0 r
        rw [heq1]
        simp
      have hfg : ((MulAut.conj h).toMonoidHom ∘ g) = g := by
        funext r; exact Fin.elim0 r
      rw [hzero, zero_add, hfg]
    | succ n =>
      rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_succ_cochainComplex]
      simp only [↓reduceDIte, eqToHom_refl, Category.id_comp, CochainComplex.of_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro f
      funext g
      simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply,
        HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]
      change f ((MulAut.conj h).toMonoidHom ∘ g) =
        (prismHomStep H h (n + 1)).hom ((inhomogeneousCochains.d (trivRep H) (n + 1)).hom f) g +
        (inhomogeneousCochains.d (trivRep H) n).hom ((prismHomStep H h n).hom f) g + f g
      simp only [prismHomStep, ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk,
        inhomogeneousCochains.d_hom_apply]
      change f ((MulAut.conj h).toMonoidHom ∘ g) =
        (∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) *
          (f (fun r => prismInsert h j g r.succ) +
            ∑ i : Fin (n + 2), (-1 : ℤ) ^ ((i : ℕ) + 1) •
              f (Fin.contractNth i (· * ·) (prismInsert h j g)))) +
        ((∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) * f (prismInsert h j (fun r => g r.succ))) +
          ∑ i : Fin (n + 1), (-1 : ℤ) ^ ((i : ℕ) + 1) •
            ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) *
              f (prismInsert h j (Fin.contractNth i (· * ·) g))) + f g
      simp only [zsmul_eq_mul, Int.cast_id]
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      -- First sum: `j = 0` gives `f (conj h ∘ g)`, `j = j'.succ` cancels `s_n f (g ∘ succ)`
      have hfirst : (∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) * f (fun r => prismInsert h j g r.succ)) =
          f ((MulAut.conj h).toMonoidHom ∘ g) -
            ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) * f (prismInsert h j (fun r => g r.succ)) := by
        rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul]
        have h0 : (fun r : Fin (n + 1) => prismInsert h 0 g r.succ) =
            (MulAut.conj h).toMonoidHom ∘ g := by
          simpa [Function.comp_def, MulAut.conj_apply] using prismInsert_zero_succ h g
        rw [h0, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hs : (fun r : Fin (n + 1) => prismInsert h j.succ g r.succ) =
            prismInsert h j (fun r => g r.succ) := prismInsert_succ_succ h j g
        rw [hs, Fin.val_succ, pow_succ]
        ring
      -- Double sum via `prism_double_sum`
      let F : Fin (n + 2) → Fin (n + 2) → ℤ := fun j i =>
        (-1 : ℤ) ^ (j : ℕ) * ((-1 : ℤ) ^ ((i : ℕ) + 1) *
          f (Fin.contractNth i (· * ·) (prismInsert h j g)))
      let G : Fin (n + 1) → Fin (n + 1) → ℤ := fun j i =>
        (-1 : ℤ) ^ ((i : ℕ) + 1) * ((-1 : ℤ) ^ (j : ℕ) *
          f (prismInsert h j (Fin.contractNth i (· * ·) g)))
      have hdbl : (∑ j : Fin (n + 2), ∑ i : Fin (n + 2), F j i) =
          -f g - ∑ j : Fin (n + 1), ∑ i : Fin (n + 1), G j i := by
        have hmain := prism_double_sum F G ?_ ?_ ?_
        · rw [hmain]
          congr 1
          simp only [F, Fin.val_last, contractNth_prismInsert_last]
          have hsign : (-1 : ℤ) ^ (n + 1) * (-1 : ℤ) ^ (n + 1 + 1) = -1 := by
            rw [← pow_add, show n + 1 + (n + 1 + 1) = 2 * (n + 1) + 1 by omega, pow_succ, pow_mul]
            norm_num
          rw [← mul_assoc, hsign, neg_one_mul]
        · intro j
          simp only [F, Fin.val_castSucc, Fin.val_succ, contractNth_prismInsert_diag h j g]
          rw [pow_succ (-1 : ℤ) j.1]
          ring
        · intro j i hij
          simp only [F, G, Fin.val_castSucc, Fin.val_succ,
            contractNth_prismInsert_lt h j i hij g]
          rw [pow_succ (-1 : ℤ) j.1]
          ring
        · intro j i hji
          simp only [F, G, Fin.val_castSucc, Fin.val_succ,
            contractNth_prismInsert_gt h j i hji g]
          rw [pow_succ (-1 : ℤ) (i.1 + 1)]
          ring
      have hswap : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), G j i) =
          ∑ j : Fin (n + 1), ∑ i : Fin (n + 1), G j i := Finset.sum_comm
      change f ((MulAut.conj h).toMonoidHom ∘ g) =
        ((∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) * f (fun r => prismInsert h j g r.succ)) +
          ∑ j : Fin (n + 2), ∑ i : Fin (n + 2), F j i) +
        ((∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) * f (prismInsert h j (fun r => g r.succ))) +
          ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), G j i) + f g
      rw [hfirst, hdbl, hswap]
      ring

private theorem inner_aut_trivial (H : Type) [Group H] (h : H) (k : ℕ) :
    trivCohomMap (MulAut.conj h).toMonoidHom k = 𝟙 _ := by
  unfold trivCohomMap groupCohomology.map
  rw [(conjHomotopy H h).homologyMap_eq k, HomologicalComplex.homologyMap_id]
  rfl

/-! ## Section 2: Equivariance, Kernel, and Canonical Split Short Exact Sequence -/

private lemma resAll_mem_inv (G : Type) [Group G] (k : ℕ) (ξ : groupCohomology (trivRep G) k) :
    resAll G k ξ ∈ InvCentralizerCohom G k := by
  intro h x
  change (trivCohomMap (conjCentralizerInv G h x) k)
    ((trivCohomMap (Subgroup.centralizer ({h⁻¹ * x * h} : Set G)).subtype k) ξ) =
    (trivCohomMap (Subgroup.centralizer ({x} : Set G)).subtype k) ξ
  have hcomp :
      (Subgroup.centralizer ({h⁻¹ * x * h} : Set G)).subtype.comp (conjCentralizerInv G h x) =
        (MulAut.conj h⁻¹).toMonoidHom.comp (Subgroup.centralizer ({x} : Set G)).subtype := by
    ext y
    simp [conjCentralizerInv, mul_assoc]
  have hmap :
      trivCohomMap (Subgroup.centralizer ({h⁻¹ * x * h} : Set G)).subtype k ≫
        trivCohomMap (conjCentralizerInv G h x) k =
      trivCohomMap (Subgroup.centralizer ({x} : Set G)).subtype k := by
    rw [← trivCohomMap_comp, hcomp, trivCohomMap_comp, inner_aut_trivial, Category.id_comp]
  exact ConcreteCategory.congr_hom hmap ξ

private def toCentralizerOne (G : Type) [Group G] :
    G →* Subgroup.centralizer ({(1 : G)} : Set G) where
  toFun g := ⟨g, by simp [Subgroup.mem_centralizer_iff]⟩
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

private theorem split_exact_sequence (G : Type) [Group G] (k : ℕ) :
    (∀ ξ : groupCohomology (trivRep G) k, resAll G k ξ ∈ InvCentralizerCohom G k) ∧
    ∃ (Φ : groupCohomology (trivRep G) k →+ InvCentralizerCohom G k)
      (π₁ : InvCentralizerCohom G k →+ groupCohomology (trivRep G) k)
      (Ψ : InvCentralizerCohom G k →+ InvNonTrivCentralizerCohom G k)
      (σ : InvNonTrivCentralizerCohom G k →+ InvCentralizerCohom G k),
      (∀ ξ, (Φ ξ).1 = resAll G k ξ) ∧
      π₁.comp Φ = AddMonoidHom.id _ ∧
      Φ.ker = ⊥ ∧
      Ψ.comp σ = AddMonoidHom.id _ ∧
      Function.Surjective Ψ ∧
      Ψ.ker = Φ.range := by
  refine ⟨resAll_mem_inv G k, ?_⟩
  let Φ : groupCohomology (trivRep G) k →+ InvCentralizerCohom G k :=
    { toFun := fun ξ => ⟨resAll G k ξ, resAll_mem_inv G k ξ⟩
      map_zero' := by ext g; exact congrArg (fun f => f g) (map_zero (resAll G k))
      map_add' := fun ξ η => by ext g; exact congrArg (fun f => f g) (map_add (resAll G k) ξ η) }
  let π₁ : InvCentralizerCohom G k →+ groupCohomology (trivRep G) k :=
    { toFun := fun α => (trivCohomMap (toCentralizerOne G) k) (α.1 1)
      map_zero' := map_zero _
      map_add' := fun α β => map_add _ (α.1 1) (β.1 1) }
  have hpiPhi : π₁.comp Φ = AddMonoidHom.id _ := by
    ext ξ
    change (trivCohomMap (toCentralizerOne G) k)
      ((trivCohomMap (Subgroup.centralizer ({(1 : G)} : Set G)).subtype k) ξ) = ξ
    have hcomp :
        (Subgroup.centralizer ({(1 : G)} : Set G)).subtype.comp (toCentralizerOne G) =
          MonoidHom.id G := by
      ext g; rfl
    have hmap :
        trivCohomMap (Subgroup.centralizer ({(1 : G)} : Set G)).subtype k ≫
          trivCohomMap (toCentralizerOne G) k = 𝟙 _ := by
      rw [← trivCohomMap_comp, hcomp, trivCohomMap_id]
    exact ConcreteCategory.congr_hom hmap ξ
  have hPhi_pi1 : ∀ α : InvCentralizerCohom G k, (Φ (π₁ α)).1 1 = α.1 1 := by
    intro α
    change (trivCohomMap (Subgroup.centralizer ({(1 : G)} : Set G)).subtype k)
      ((trivCohomMap (toCentralizerOne G) k) (α.1 1)) = α.1 1
    have hcomp :
        (toCentralizerOne G).comp (Subgroup.centralizer ({(1 : G)} : Set G)).subtype =
          MonoidHom.id _ := by
      ext x; rfl
    have hmap :
        trivCohomMap (toCentralizerOne G) k ≫
          trivCohomMap (Subgroup.centralizer ({(1 : G)} : Set G)).subtype k = 𝟙 _ := by
      rw [← trivCohomMap_comp, hcomp, trivCohomMap_id]
    exact ConcreteCategory.congr_hom hmap (α.1 1)
  let Ψ : InvCentralizerCohom G k →+ InvNonTrivCentralizerCohom G k :=
    { toFun := fun α =>
        ⟨fun g => α.1 g.1 - (Φ (π₁ α)).1 g.1, by
          intro h x
          have hsub : α.1 - (Φ (π₁ α)).1 ∈ InvCentralizerCohom G k :=
            (InvCentralizerCohom G k).sub_mem α.2 (Φ (π₁ α)).2
          exact hsub h x.1⟩
      map_zero' := by ext g; simp
      map_add' := fun α β => by
        ext g
        change (α.1 g.1 + β.1 g.1) - (Φ (π₁ (α + β))).1 g.1 =
          (α.1 g.1 - (Φ (π₁ α)).1 g.1) + (β.1 g.1 - (Φ (π₁ β)).1 g.1)
        rw [map_add, map_add]
        change (α.1 g.1 + β.1 g.1) - ((Φ (π₁ α)).1 g.1 + (Φ (π₁ β)).1 g.1) = _
        abel }
  classical
  let σ : InvNonTrivCentralizerCohom G k →+ InvCentralizerCohom G k :=
    { toFun := fun β =>
        ⟨fun g => if hg : g = 1 then 0 else β.1 ⟨g, hg⟩, by
          intro h x
          by_cases hx : x = 1
          · subst hx
            have h1 : h⁻¹ * (1 : G) * h = 1 := by group
            simp only [h1, ↓reduceDIte]
            exact map_zero _
          · have hne : h⁻¹ * x * h ≠ 1 := by
              intro hc
              apply hx
              have h1 : h * (h⁻¹ * x * h) * h⁻¹ = h * 1 * h⁻¹ := congrArg (fun t => h * t * h⁻¹) hc
              simpa [mul_assoc] using h1
            simp only [hx, hne, ↓reduceDIte]
            exact β.2 h ⟨x, hx⟩⟩
      map_zero' := by
        ext g
        by_cases hg : g = 1 <;> simp [hg]
      map_add' := fun β₁ β₂ => by
        ext g
        by_cases hg : g = 1 <;> simp [hg] }
  have hPsiSigma : Ψ.comp σ = AddMonoidHom.id _ := by
    ext β g
    have hpi : π₁ (σ β) = 0 := by
      change (trivCohomMap (toCentralizerOne G) k) (if h : (1 : G) = 1 then 0 else _) = 0
      simp only [↓reduceDIte]
      exact map_zero _
    change (if hg : g.1 = 1 then 0 else β.1 ⟨g.1, hg⟩) - (Φ (π₁ (σ β))).1 g.1 = β.1 g
    rw [hpi, map_zero, dif_neg g.2]
    change β.1 g - 0 = β.1 g
    rw [sub_zero]
  refine ⟨Φ, π₁, Ψ, σ, fun _ => rfl, hpiPhi, ?_, hPsiSigma, ?_, ?_⟩
  · rw [AddMonoidHom.ker_eq_bot_iff]
    intro ξ₁ ξ₂ h
    have h1 := congrArg π₁ h
    have h2 : π₁ (Φ ξ₁) = ξ₁ := congrArg (fun f => f ξ₁) hpiPhi
    have h3 : π₁ (Φ ξ₂) = ξ₂ := congrArg (fun f => f ξ₂) hpiPhi
    rw [h2, h3] at h1
    exact h1
  · intro β
    exact ⟨σ β, congrArg (fun f => f β) hPsiSigma⟩
  · ext α
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
    constructor
    · intro hα
      refine ⟨π₁ α, ?_⟩
      ext g
      by_cases hg : g = 1
      · subst hg
        exact hPhi_pi1 α
      · have h0 := congrArg (fun β : InvNonTrivCentralizerCohom G k => β.1 ⟨g, hg⟩) hα
        change α.1 g - (Φ (π₁ α)).1 g = 0 at h0
        exact (sub_eq_zero.mp h0).symm
    · rintro ⟨ξ, rfl⟩
      ext g
      have h1 : π₁ (Φ ξ) = ξ := congrArg (fun f => f ξ) hpiPhi
      change (Φ ξ).1 g.1 - (Φ (π₁ (Φ ξ))).1 g.1 = 0
      rw [h1, sub_self]

/-! ## Section 3: Conjugacy-Class Decomposition of Target and Cokernel -/

/-- Conjugation isomorphism `Z_G(x) →* Z_G(y)` given `h⁻¹ * x * h = y`. -/
private def conjIso (G : Type) [Group G] (h x y : G) (hxy : h⁻¹ * x * h = y) :
    Subgroup.centralizer ({x} : Set G) →* Subgroup.centralizer ({y} : Set G) where
  toFun z := ⟨h⁻¹ * z.1 * h, by
    rw [Subgroup.mem_centralizer_iff]
    intro w hw
    rw [Set.mem_singleton_iff] at hw
    subst hw
    rw [← hxy]
    have hz : x * z.1 = z.1 * x := Subgroup.mem_centralizer_iff.mp z.2 x rfl
    calc h⁻¹ * x * h * (h⁻¹ * z.1 * h)
        = h⁻¹ * (x * z.1) * h := by group
      _ = h⁻¹ * (z.1 * x) * h := by rw [hz]
      _ = h⁻¹ * z.1 * h * (h⁻¹ * x * h) := by group⟩
  map_one' := by ext; simp
  map_mul' a b := by
    ext
    change h⁻¹ * (a.1 * b.1) * h = (h⁻¹ * a.1 * h) * (h⁻¹ * b.1 * h)
    group

private lemma trivCohomMap_conjIso_indep (G : Type) [Group G] (k : ℕ)
    (h₁ h₂ x y : G) (h₁xy : h₁⁻¹ * x * h₁ = y) (h₂xy : h₂⁻¹ * x * h₂ = y) :
    trivCohomMap (conjIso G h₁ x y h₁xy) k = trivCohomMap (conjIso G h₂ x y h₂xy) k := by
  let w : Subgroup.centralizer ({y} : Set G) := ⟨h₁⁻¹ * h₂, by
    rw [Subgroup.mem_centralizer_iff]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    rw [hz]
    have h1 : x * h₁ = h₁ * y := by
      have := congrArg (fun t => h₁ * t) h₁xy
      simpa [mul_assoc] using this
    have h2 : h₂ * y = x * h₂ := by
      have := congrArg (fun t => h₂ * t) h₂xy
      simpa [mul_assoc] using this.symm
    calc y * (h₁⁻¹ * h₂) = h₁⁻¹ * (h₁ * y) * h₁⁻¹ * h₂ := by group
      _ = h₁⁻¹ * (x * h₁) * h₁⁻¹ * h₂ := by rw [← h1]
      _ = h₁⁻¹ * (x * h₂) := by group
      _ = h₁⁻¹ * (h₂ * y) := by rw [← h2]
      _ = h₁⁻¹ * h₂ * y := by group⟩
  have hcomp : conjIso G h₁ x y h₁xy =
      (MulAut.conj w).toMonoidHom.comp (conjIso G h₂ x y h₂xy) := by
    ext z
    change h₁⁻¹ * z.1 * h₁ = (h₁⁻¹ * h₂) * (h₂⁻¹ * z.1 * h₂) * (h₁⁻¹ * h₂)⁻¹
    group
  rw [hcomp, trivCohomMap_comp, inner_aut_trivial, Category.id_comp]

private lemma conj_exists_of_mk_eq (G : Type) [Group G] {x y : G}
    (h : ConjClasses.mk x = ConjClasses.mk y) : ∃ g : G, g⁻¹ * x * g = y := by
  have hconj : IsConj y x := (ConjClasses.mk_eq_mk_iff_isConj).mp h.symm
  rw [isConj_iff] at hconj
  rcases hconj with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  rw [← hc]
  group

private lemma trivCohomMap_conjIso_comp_inv (G : Type) [Group G] (k : ℕ)
    (h x y : G) (h₁ h₂ : G) (hh₁ : h₁⁻¹ * (h⁻¹ * x * h) * h₁ = y) (hh₂ : h₂⁻¹ * x * h₂ = y) :
    trivCohomMap (conjIso G h₁ (h⁻¹ * x * h) y hh₁) k ≫
      trivCohomMap (conjCentralizerInv G h x) k =
    trivCohomMap (conjIso G h₂ x y hh₂) k := by
  have hprod : (h * h₁)⁻¹ * x * (h * h₁) = y := by
    calc (h * h₁)⁻¹ * x * (h * h₁)
        = h₁⁻¹ * (h⁻¹ * x * h) * h₁ := by group
      _ = y := hh₁
  have hcomp : (conjIso G h₁ (h⁻¹ * x * h) y hh₁).comp (conjCentralizerInv G h x) =
      conjIso G (h * h₁) x y hprod := by
    ext z
    change h₁⁻¹ * (h⁻¹ * z.1 * h) * h₁ = (h * h₁)⁻¹ * z.1 * (h * h₁)
    group
  rw [← trivCohomMap_comp, hcomp]
  exact trivCohomMap_conjIso_indep G k _ _ _ _ hprod hh₂

private lemma trivCohomMap_conjIso_self (G : Type) [Group G] (k : ℕ)
    (h y : G) (hh : h⁻¹ * y * h = y) :
    trivCohomMap (conjIso G h y y hh) k = 𝟙 _ := by
  have h1 : (1 : G)⁻¹ * y * 1 = y := by group
  have hid : conjIso G 1 y y h1 = MonoidHom.id _ := by
    ext z
    change (1 : G)⁻¹ * z.1 * 1 = z.1
    group
  rw [trivCohomMap_conjIso_indep G k h 1 y y hh h1, hid, trivCohomMap_id]

private theorem conjugacy_decomposition (G : Type) [Group G] (k : ℕ)
    (rep : ConjClasses G → G) (hrep : ∀ c, ConjClasses.mk (rep c) = c)
    (_ : rep (ConjClasses.mk 1) = 1) :
    Function.Bijective
      (fun (α : InvCentralizerCohom G k) (c : ConjClasses G) => α.1 (rep c)) ∧
    Function.Bijective
      (fun (α : InvNonTrivCentralizerCohom G k)
        (c : {c : ConjClasses G // c ≠ ConjClasses.mk 1}) =>
        α.1 ⟨rep c.1, fun h1 => c.2 (by
          have hmk := congrArg ConjClasses.mk h1
          simpa [hrep c.1] using hmk)⟩) := by
  have hex : ∀ x : G, ∃ h : G, h⁻¹ * x * h = rep (ConjClasses.mk x) := fun x =>
    conj_exists_of_mk_eq G (hrep (ConjClasses.mk x)).symm
  let hOf : G → G := fun x => Classical.choose (hex x)
  have hhOf : ∀ x : G, (hOf x)⁻¹ * x * hOf x = rep (ConjClasses.mk x) := fun x =>
    Classical.choose_spec (hex x)
  have hmk_conj : ∀ h x : G, ConjClasses.mk (h⁻¹ * x * h) = ConjClasses.mk x := by
    intro h x
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
    exact ⟨h, by group⟩
  constructor
  · constructor
    · intro α β hαβ
      ext x
      rcases hex x with ⟨h, hh⟩
      have hα := α.2 h x
      have hβ := β.2 h x
      rw [← hα, ← hβ]
      have hval : α.1 (h⁻¹ * x * h) = β.1 (h⁻¹ * x * h) := by
        rw [hh]
        exact congrFun hαβ (ConjClasses.mk x)
      rw [hval]
    · intro β
      let αfun : ∀ x : G, groupCohomology (trivRep (Subgroup.centralizer ({x} : Set G))) k :=
        fun x => (trivCohomMap (conjIso G (hOf x) x (rep (ConjClasses.mk x)) (hhOf x)) k)
          (β (ConjClasses.mk x))
      have hα_inv : αfun ∈ InvCentralizerCohom G k := by
        intro h x
        have hstep : ∀ (c₁ c₂ : ConjClasses G) (_ : c₁ = c₂)
            (h₁ : G) (hh₁ : h₁⁻¹ * (h⁻¹ * x * h) * h₁ = rep c₁)
            (h₂ : G) (hh₂ : h₂⁻¹ * x * h₂ = rep c₂),
            (trivCohomMap (conjCentralizerInv G h x) k)
              ((trivCohomMap (conjIso G h₁ (h⁻¹ * x * h) (rep c₁) hh₁) k) (β c₁)) =
            (trivCohomMap (conjIso G h₂ x (rep c₂) hh₂) k) (β c₂) := by
          rintro c₁ _ rfl h₁ hh₁ h₂ hh₂
          exact ConcreteCategory.congr_hom
            (trivCohomMap_conjIso_comp_inv G k h x (rep c₁) h₁ h₂ hh₁ hh₂) (β c₁)
        exact hstep (ConjClasses.mk (h⁻¹ * x * h)) (ConjClasses.mk x) (hmk_conj h x)
          (hOf (h⁻¹ * x * h)) (hhOf (h⁻¹ * x * h)) (hOf x) (hhOf x)
      refine ⟨⟨αfun, hα_inv⟩, ?_⟩
      funext c
      have hstep : ∀ (c₁ c₂ : ConjClasses G) (_ : c₁ = c₂)
          (h₁ : G) (hh₁ : h₁⁻¹ * rep c₂ * h₁ = rep c₁),
          (trivCohomMap (conjIso G h₁ (rep c₂) (rep c₁) hh₁) k) (β c₁) = β c₂ := by
        rintro c₁ _ rfl h₁ hh₁
        exact ConcreteCategory.congr_hom (trivCohomMap_conjIso_self G k h₁ (rep c₁) hh₁) (β c₁)
      exact hstep (ConjClasses.mk (rep c)) c (hrep c) (hOf (rep c)) (hhOf (rep c))
  · have hmk_ne : ∀ x : {g : G // g ≠ 1}, ConjClasses.mk x.1 ≠ ConjClasses.mk 1 := by
      intro x hc
      apply x.2
      have hconj := (ConjClasses.mk_eq_mk_iff_isConj).mp hc
      rw [isConj_iff] at hconj
      rcases hconj with ⟨c, hc⟩
      have h1 : c⁻¹ * (c * x.1 * c⁻¹) * c = c⁻¹ * 1 * c := congrArg (fun t => c⁻¹ * t * c) hc
      simpa [mul_assoc] using h1
    constructor
    · intro α β hαβ
      ext x
      rcases hex x.1 with ⟨h, hh⟩
      have hα := α.2 h x
      have hβ := β.2 h x
      rw [← hα, ← hβ]
      have hgen : ∀ (y₁ y₂ : {g : G // g ≠ 1}), y₁ = y₂ → α.1 y₂ = β.1 y₂ → α.1 y₁ = β.1 y₁ := by
        rintro y _ rfl h; exact h
      have hval := hgen
        ⟨h⁻¹ * x.1 * h, by
          intro hc
          apply x.2
          have h1 : h * (h⁻¹ * x.1 * h) * h⁻¹ = h * 1 * h⁻¹ := congrArg (fun t => h * t * h⁻¹) hc
          simpa [mul_assoc] using h1⟩
        ⟨rep (ConjClasses.mk x.1), fun h1 => hmk_ne x (by
          have hmk' := congrArg ConjClasses.mk h1
          simpa [hrep (ConjClasses.mk x.1)] using hmk')⟩
        (Subtype.ext hh)
        (congrFun hαβ ⟨ConjClasses.mk x.1, hmk_ne x⟩)
      rw [hval]
    · intro β
      let αfun : ∀ x : {g : G // g ≠ 1},
          groupCohomology (trivRep (Subgroup.centralizer ({x.1} : Set G))) k :=
        fun x => (trivCohomMap (conjIso G (hOf x.1) x.1 (rep (ConjClasses.mk x.1)) (hhOf x.1)) k)
          (β ⟨ConjClasses.mk x.1, hmk_ne x⟩)
      have hα_inv : αfun ∈ InvNonTrivCentralizerCohom G k := by
        intro h x
        have hstep : ∀ (c₁ c₂ : {c : ConjClasses G // c ≠ ConjClasses.mk 1}) (_ : c₁ = c₂)
            (h₁ : G) (hh₁ : h₁⁻¹ * (h⁻¹ * x.1 * h) * h₁ = rep c₁.1)
            (h₂ : G) (hh₂ : h₂⁻¹ * x.1 * h₂ = rep c₂.1),
            (trivCohomMap (conjCentralizerInv G h x.1) k)
              ((trivCohomMap (conjIso G h₁ (h⁻¹ * x.1 * h) (rep c₁.1) hh₁) k) (β c₁)) =
            (trivCohomMap (conjIso G h₂ x.1 (rep c₂.1) hh₂) k) (β c₂) := by
          rintro c₁ _ rfl h₁ hh₁ h₂ hh₂
          exact ConcreteCategory.congr_hom
            (trivCohomMap_conjIso_comp_inv G k h x.1 (rep c₁.1) h₁ h₂ hh₁ hh₂) (β c₁)
        exact hstep
          ⟨ConjClasses.mk (h⁻¹ * x.1 * h), hmk_ne ⟨h⁻¹ * x.1 * h, by
            intro hc
            apply x.2
            have h1 : h * (h⁻¹ * x.1 * h) * h⁻¹ = h * 1 * h⁻¹ := congrArg (fun t => h * t * h⁻¹) hc
            simpa [mul_assoc] using h1⟩⟩
          ⟨ConjClasses.mk x.1, hmk_ne x⟩
          (Subtype.ext (hmk_conj h x.1))
          (hOf (h⁻¹ * x.1 * h)) (hhOf (h⁻¹ * x.1 * h)) (hOf x.1) (hhOf x.1)
      refine ⟨⟨αfun, hα_inv⟩, ?_⟩
      funext c
      have hstep : ∀ (c₁ c₂ : {c : ConjClasses G // c ≠ ConjClasses.mk 1}) (_ : c₁ = c₂)
          (h₁ : G) (hh₁ : h₁⁻¹ * rep c₂.1 * h₁ = rep c₁.1),
          (trivCohomMap (conjIso G h₁ (rep c₂.1) (rep c₁.1) hh₁) k) (β c₁) = β c₂ := by
        rintro c₁ _ rfl h₁ hh₁
        exact ConcreteCategory.congr_hom (trivCohomMap_conjIso_self G k h₁ (rep c₁.1) hh₁) (β c₁)
      exact hstep
        ⟨ConjClasses.mk (rep c.1), by rw [hrep c.1]; exact c.2⟩
        c
        (Subtype.ext (hrep c.1))
        (hOf (rep c.1)) (hhOf (rep c.1))

end OMA.P_mo_159358

theorem OMA.solution : type_of% @OMA.S_mo_159358.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro H _ h k
    exact OMA.P_mo_159358.inner_aut_trivial H h k
  · intro G _ _ k
    exact OMA.P_mo_159358.split_exact_sequence G k
  · intro G _ _ k rep hrep hrep1
    exact OMA.P_mo_159358.conjugacy_decomposition G k rep hrep hrep1
