import OMAReductions.R_mo_364725_R1

-- Credit: @para1lel

namespace OMA.R_mo_364725_R1_H2_R1

open OMA.S_mo_364725 OMA.R_mo_364725_R1

private abbrev Faces (m : ℕ) := Finset (Finset (Fin m))
private abbrev Coefficients (m : ℕ) := Finset (Fin m) → ℤ

private def Eligible {m : ℕ} (X Y : Faces m) (n : ℕ) : Prop :=
  X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧
    (∀ s : Finset (Fin m), s.card = n → s ∈ Y) ∧
    ∀ s ∈ Y, s.card < n → s ∈ X

private def RelativeOnto {m : ℕ} (X Y : Faces m) (n : ℕ) : Prop :=
  ∀ c : Coefficients m, (∀ s, c s ≠ 0 → s ∈ Y ∧ s ∉ X ∧ s.card = n) →
    ∃ d : Coefficients m, IsChain Y n d ∧ ∀ s ∉ X, bd d s = c s

private def RelativeOneToOne {m : ℕ} (X Y : Faces m) (n : ℕ) : Prop :=
  ∀ d : Coefficients m, IsChain Y n d → (∀ s ∉ X, bd d s = 0) → IsChain X n d

private lemma bd_isChain {m p : ℕ} {X : Faces m} (hX : IsComplex X)
    {d : Coefficients m} (hd : IsChain X (p + 1) d) : IsChain X p (bd d) := by
  classical
  intro s hs
  have hex : ∃ v ∈ Finset.univ \ s, d (insert v s) ≠ 0 := by
    by_contra! h
    apply hs
    unfold bd
    exact Finset.sum_eq_zero fun v hv => by rw [h v hv, mul_zero]
  obtain ⟨v, hv, hne⟩ := hex
  have hv' : v ∉ s := (Finset.mem_sdiff.mp hv).2
  obtain ⟨hmem, hcard⟩ := hd _ hne
  rw [Finset.card_insert_of_notMem hv'] at hcard
  have hsCard : s.card = p + 1 := by omega
  have hne' : s.Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨hX.2 _ hmem _ hne' (Finset.subset_insert _ _), hsCard⟩

private lemma chain_add_mul {m p : ℕ} {X : Faces m} {c d : Coefficients m}
    (hc : IsChain X p c) (hd : IsChain X p d) (a : ℤ) :
    IsChain X p (fun s => c s + a * d s) := by
  intro s hs
  by_cases hcs : c s = 0
  · apply hd s
    intro hds
    exact hs (by simp [hcs, hds])
  · exact hc s hcs

private lemma acyclic_of_relative {m n : ℕ} {X Y : Faces m}
    (hn : 0 < n) (hY : Eligible X Y n) (hX : Acyclic X)
    (hOnto : RelativeOnto X Y n) (hOne : RelativeOneToOne X Y n) : Acyclic Y := by
  classical
  intro p c hc hbd
  have liftChain {q : ℕ} {e : Coefficients m} (he : IsChain X q e) : IsChain Y q e :=
    fun s hs => ⟨hY.1 (he s hs).1, (he s hs).2⟩
  by_cases hp : p + 1 = n
  · let cut : Coefficients m := fun s => if s ∈ X then 0 else c s
    have hcut (s : Finset (Fin m)) (hs : cut s ≠ 0) : s ∈ Y ∧ s ∉ X ∧ s.card = n := by
      have hx : s ∉ X := by intro hx; exact hs (if_pos hx)
      have hy := hc s (by simpa only [cut, if_neg hx] using hs)
      exact ⟨hy.1, hx, hy.2.trans hp⟩
    obtain ⟨d, hd, hrel⟩ := hOnto cut hcut
    have hd' : IsChain Y (p + 1) d := hp.symm ▸ hd
    let c' : Coefficients m := fun s => c s + (-1) * bd d s
    have hc'Y : IsChain Y p c' := chain_add_mul hc (bd_isChain hY.2.1 hd') (-1)
    have hc'X : IsChain X p c' := by
      intro s hs
      have hx : s ∈ X := by
        by_contra hnot
        exact hs (by simp [c', hrel s hnot, cut, hnot])
      exact ⟨hx, (hc'Y s hs).2⟩
    have hb' (s : Finset (Fin m)) : bd c' s = 0 := by
      change bd (fun t => c t + (-1) * bd d t) s = 0
      rw [bd_add_mul, hbd, bd_bd]
      ring
    obtain ⟨e, he, hbe⟩ := hX p c' hc'X hb'
    refine ⟨fun s => e s + 1 * d s, chain_add_mul (liftChain he) hd' 1, fun s => ?_⟩
    rw [bd_add_mul, hbe]
    change c s + (-1) * bd d s + 1 * bd d s = c s
    ring
  · have hcX : IsChain X p c := by
      by_cases hp' : p = n
      · subst p
        exact hOne c hc (fun s _ => hbd s)
      · intro s hs
        obtain ⟨hmem, hcard⟩ := hc s hs
        have hle := hY.2.2.1.2 s hmem
        exact ⟨hY.2.2.2.2 s hmem (by omega), hcard⟩
    obtain ⟨d, hd, hb⟩ := hX p c hcX hbd
    exact ⟨d, liftChain hd, hb⟩

private lemma onto_of_acyclic {m n : ℕ} {X Y : Faces m} (hn : 2 ≤ n)
    (hY : Eligible X Y n) (haX : Acyclic X) (haY : Acyclic Y) : RelativeOnto X Y n := by
  intro c hc
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 + 1 := ⟨n - 2, by omega⟩
  have hc' : IsChain Y (p + 1) c := fun s hs => ⟨(hc s hs).1, (hc s hs).2.2⟩
  have hbcY : IsChain Y p (bd c) := bd_isChain hY.2.1 hc'
  have hbcX : IsChain X p (bd c) := by
    intro s hs
    obtain ⟨hmem, hcard⟩ := hbcY s hs
    exact ⟨hY.2.2.2.2 s hmem (by omega), hcard⟩
  obtain ⟨e, he, hbe⟩ := haX p (bd c) hbcX (bd_bd c)
  let c' : Coefficients m := fun s => c s + (-1) * e s
  have hc'Y : IsChain Y (p + 1) c' := chain_add_mul hc' (fun s hs => ⟨hY.1 (he s hs).1, (he s hs).2⟩) (-1)
  have hb' (s : Finset (Fin m)) : bd c' s = 0 := by
    change bd (fun t => c t + (-1) * e t) s = 0
    rw [bd_add_mul, hbe]
    ring
  obtain ⟨d, hd, hbd⟩ := haY (p + 1) c' hc'Y hb'
  refine ⟨d, hd, fun s hs => ?_⟩
  have hes : e s = 0 := by by_contra h; exact hs (he s h).1
  rw [hbd]
  simp [c', hes]

private lemma relative_of_acyclic {m n : ℕ} {X Y : Faces m} (hn : 2 ≤ n)
    (hY : Eligible X Y n) (haX : Acyclic X) (haY : Acyclic Y) :
    RelativeOnto X Y n ∧ RelativeOneToOne X Y n := by
  refine ⟨onto_of_acyclic hn hY haX haY, ?_⟩
  intro d hd hz
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  have hbdY : IsChain Y p (bd d) := bd_isChain hY.2.1 hd
  have hbdX : IsChain X p (bd d) := by
    intro s hs
    exact ⟨by_contradiction fun hnot => hs (hz s hnot), (hbdY s hs).2⟩
  obtain ⟨e, he, hbe⟩ := haX p (bd d) hbdX (bd_bd d)
  have heY : IsChain Y (p + 1) e := fun s hs => ⟨hY.1 (he s hs).1, (he s hs).2⟩
  have hcycle (s : Finset (Fin m)) : bd (fun t => d t + (-1) * e t) s = 0 := by
    rw [bd_add_mul, hbe]
    ring
  obtain ⟨z, hzchain, hzb⟩ := haY (p + 1) _ (chain_add_mul hd heY (-1)) hcycle
  have hz0 (s : Finset (Fin m)) : z s = 0 := by
    by_contra hne
    obtain ⟨hs, hc⟩ := hzchain s hne
    have hle := hY.2.2.1.2 s hs
    omega
  have hde : d = e := by
    funext s
    have hc := hzb s
    simp only [bd, hz0, mul_zero, Finset.sum_const_zero] at hc
    linarith
  exact hde.symm ▸ he

/-- The added faces preserve integral acyclicity exactly when the relative top
boundary is onto and has zero kernel. -/
private theorem acyclic_iff_relative {m n : ℕ} {X Y : Faces m} (hn : 2 ≤ n)
    (hY : Eligible X Y n) (haX : Acyclic X) :
    Acyclic Y ↔ RelativeOnto X Y n ∧ RelativeOneToOne X Y n :=
  ⟨relative_of_acyclic hn hY haX, fun h => acyclic_of_relative (by omega) hY haX h.1 h.2⟩

/-- Complete the skeleton with top faces whose relative boundaries span the lattice
of added codimension-one faces. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (X : Faces m), 3 ≤ n → IsComplex X → HasDim X n →
    (∀ v : Fin m, {v} ∈ X) → Acyclic X →
    (∀ s : Finset (Fin m), s.card = n - 1 → s ∈ X) →
    ∃ Y : Faces m, Eligible X Y n ∧ RelativeOnto X Y n

/-- Among completions with spanning relative boundaries, one can choose a family
whose relative boundary has zero kernel. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (X : Faces m), 3 ≤ n → IsComplex X → HasDim X n → Acyclic X →
    (∃ Y : Faces m, Eligible X Y n ∧ RelativeOnto X Y n) →
    ∃ Z : Faces m, Eligible X Z n ∧ RelativeOnto X Z n ∧ RelativeOneToOne X Z n

set_option maxHeartbeats 450000 in
theorem main : H1 → H2 → OMA.R_mo_364725_R1.H2 := by
  intro hOnto hInject n m X hn hX hd hv ha hs
  obtain ⟨Y, hY, hsurj, hinj⟩ := hInject n m X hn hX hd ha (hOnto n m X hn hX hd hv ha hs)
  exact ⟨Y, hY.1, hY.2.1, hY.2.2.1, (acyclic_iff_relative (by omega) hY ha).mpr ⟨hsurj, hinj⟩, hY.2.2.2.1⟩

end OMA.R_mo_364725_R1_H2_R1
