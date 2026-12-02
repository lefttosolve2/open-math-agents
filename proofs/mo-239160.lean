import OMAStatements.S_mo_239160
import Mathlib

open OMA.S_mo_239160

private lemma permBits_of_perm (p : Ax → Equiv.Perm V) :
    PermBits (fun i x y => decide (p i x = y)) := by
  constructor
  · intro i x
    refine ⟨p i x, by simp, ?_⟩
    intro y hy
    have h : p i x = y := by simpa using hy
    exact h.symm
  · intro i y
    refine ⟨(p i).symm y, by simp, ?_⟩
    intro x hx
    have h : p i x = y := by simpa using hx
    exact (p i).eq_symm_apply.mpr h

private lemma perm_of_permBits {b : Bits} (hb : PermBits b) :
    ∃ p : Ax → Equiv.Perm V, ∀ i x y, b i x y = true ↔ p i x = y := by
  choose f hf using fun i x => (hb.1 i x).exists
  choose g hg using fun i y => (hb.2 i y).exists
  refine ⟨fun i => ⟨f i, g i, ?_, ?_⟩, ?_⟩
  · intro x
    exact (hb.2 i (f i x)).unique (hg i (f i x)) (hf i x)
  · intro y
    exact (hb.1 i (g i y)).unique (hf i (g i y)) (hg i y)
  · intro i x y
    constructor
    · intro hxy
      exact ((hb.1 i x).unique hxy (hf i x)).symm
    · rintro rfl
      exact hf i x

private lemma applyPerm_injective (s : Equiv.Perm Ax) (p : Ax → Equiv.Perm V) :
    Function.Injective (fun (t : T) i => p i (t (s i))) := by
  intro t₁ t₂ h
  funext j
  have hj := congr_fun h (s.symm j)
  simpa using (p (s.symm j)).injective hj

private lemma decode_eq_image (M : Sq) (s : Equiv.Perm Ax) {b : Bits} {p : Ax → Equiv.Perm V}
    (hbp : ∀ i x y, b i x y = true ↔ p i x = y) :
    decode M s b = M.image (fun t i => p i (t (s i))) := by
  ext u
  simp only [decode, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨t, htM, ht⟩
    refine ⟨t, htM, ?_⟩
    funext i
    exact (hbp i (t (s i)) (u i)).mp (ht i)
  · rintro ⟨t, htM, rfl⟩
    refine ⟨t, htM, ?_⟩
    intro i
    exact (hbp i (t (s i)) (p i (t (s i)))).mpr rfl

theorem OMA.solution : type_of% @OMA.S_mo_239160.main := by
  intro L M _ _ U k
  constructor
  · rintro ⟨⟨s, p, rfl⟩, hk⟩
    let b : Bits := fun i x y => decide (p i x = y)
    let φ : T → T := fun t i => p i (t (s i))
    let marked : Sq := M.filter (fun t => φ t ∈ L)
    have hbp : ∀ i x y, b i x y = true ↔ p i x = y := fun i x y => by simp [b]
    refine ⟨s, b, marked, ⟨permBits_of_perm p, Finset.filter_subset _ M, ?_, ?_⟩,
      decode_eq_image M s hbp⟩
    · have himg : marked.image φ = M.image φ ∩ L := by
        ext u
        simp only [marked, Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
        constructor
        · rintro ⟨t, ⟨htM, htL⟩, rfl⟩
          exact ⟨⟨t, htM, rfl⟩, htL⟩
        · rintro ⟨⟨t, htM, rfl⟩, htL⟩
          exact ⟨t, ⟨htM, htL⟩, rfl⟩
      rw [← Finset.card_image_of_injective marked (applyPerm_injective s p), himg]
      exact hk
    · intro t ht u huL
      have hφL : φ t ∈ L := (Finset.mem_filter.mp ht).2
      have hne : φ t ≠ u := fun h => huL (h ▸ hφL)
      obtain ⟨i, hi⟩ : ∃ i, p i (t (s i)) ≠ u i := by
        by_contra h
        push Not at h
        exact hne (funext h)
      exact ⟨i, by simp [b, hi]⟩
  · rintro ⟨s, b, marked, ⟨hb, hsub, hk, hforbid⟩, hdec⟩
    obtain ⟨p, hbp⟩ := perm_of_permBits hb
    let φ : T → T := fun t i => p i (t (s i))
    have hU : U = M.image φ := by
      rw [← hdec, decode_eq_image M s hbp]
    refine ⟨⟨s, p, hU⟩, ?_⟩
    have himg_sub : marked.image φ ⊆ U ∩ L := by
      intro u hu
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
      refine Finset.mem_inter.mpr ⟨?_, ?_⟩
      · rw [hU]
        exact Finset.mem_image_of_mem φ (hsub ht)
      · by_contra hnotL
        obtain ⟨i, hi⟩ := hforbid t ht (φ t) hnotL
        have htrue : b i (t (s i)) (p i (t (s i))) = true :=
          (hbp i (t (s i)) (p i (t (s i)))).mpr rfl
        simp [φ, htrue] at hi
    calc
      k ≤ marked.card := hk
      _ = (marked.image φ).card := (Finset.card_image_of_injective marked (applyPerm_injective s p)).symm
      _ ≤ (U ∩ L).card := Finset.card_le_card himg_sub
