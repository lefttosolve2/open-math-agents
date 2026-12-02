import OMAStatements.S_mo_239160
import Mathlib

namespace OMA.S_mo_239160

private lemma action_injective (s : Equiv.Perm Ax) (p : Ax → Equiv.Perm V) :
    Function.Injective (fun (t : T) (i : Ax) => p i (t (s i))) := by
  intro t₁ t₂ h
  funext j
  have h1 := congrFun h (s.symm j)
  have h2 := (p (s.symm j)).injective h1
  simpa using h2

private lemma permBits_iff (b : Bits) :
    PermBits b ↔ ∃ p : Ax → Equiv.Perm V, ∀ i x y, b i x y = true ↔ p i x = y := by
  constructor
  · rintro ⟨h1, h2⟩
    choose f hf using fun i x => (h1 i x).exists
    have hbij : ∀ i, Function.Bijective (f i) := by
      intro i
      constructor
      · intro x₁ x₂ hfx
        have huniq := (h2 i (f i x₁)).unique (hf i x₁) (hfx ▸ hf i x₂)
        exact huniq
      · intro y
        obtain ⟨x, hx⟩ := (h2 i y).exists
        exact ⟨x, (h1 i x).unique (hf i x) hx⟩
    refine ⟨fun i => Equiv.ofBijective (f i) (hbij i), fun i x y => ?_⟩
    constructor
    · intro hxy
      exact (h1 i x).unique (hf i x) hxy
    · intro hfx
      rw [← hfx]
      exact hf i x
  · rintro ⟨p, hp⟩
    constructor
    · intro i x
      exact ⟨p i x, (hp i x (p i x)).mpr rfl, fun y hy => ((hp i x y).mp hy).symm⟩
    · intro i y
      exact ⟨(p i).symm y, (hp i ((p i).symm y) y).mpr (by simp),
        fun x hx => by
          have := (hp i x y).mp hx
          exact (p i).injective (by simp [this])⟩

private lemma decode_eq_image (M : Sq) (s : Equiv.Perm Ax) (b : Bits) (p : Ax → Equiv.Perm V)
    (hp : ∀ i x y, b i x y = true ↔ p i x = y) :
    decode M s b = M.image (fun t i => p i (t (s i))) := by
  ext u
  simp only [decode, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨t, ht, hbit⟩
    refine ⟨t, ht, ?_⟩
    funext i
    exact (hp i (t (s i)) (u i)).mp (hbit i)
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, fun i => (hp i (t (s i)) (p i (t (s i)))).mpr rfl⟩

private lemma solution_aux : ∀ (L M : Sq), Latin L → Latin M → ∀ (U : Sq) (k : ℕ),
    (MainClass M U ∧ k ≤ (U ∩ L).card) ↔
    ∃ (s : Equiv.Perm Ax) (b : Bits) (marked : Sq), Feasible L M k s b marked ∧ decode M s b = U := by
  intro L M _ _ U k
  constructor
  · rintro ⟨⟨s, p, rfl⟩, hk⟩
    let φ : T → T := fun t i => p i (t (s i))
    let b : Bits := fun i x y => decide (p i x = y)
    have hp : ∀ i x y, b i x y = true ↔ p i x = y := fun i x y => by simp [b]
    have hpb : PermBits b := (permBits_iff b).mpr ⟨p, hp⟩
    let marked : Sq := M.filter fun t => φ t ∈ L
    refine ⟨s, b, marked, ⟨hpb, Finset.filter_subset _ _, ?_, ?_⟩, decode_eq_image M s b p hp⟩
    · have him : marked.image φ = M.image φ ∩ L := by
        ext u
        simp only [marked, Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
        constructor
        · rintro ⟨t, ⟨htM, htL⟩, rfl⟩
          exact ⟨⟨t, htM, rfl⟩, htL⟩
        · rintro ⟨⟨t, htM, rfl⟩, htL⟩
          exact ⟨t, ⟨htM, htL⟩, rfl⟩
      rw [← Finset.card_image_of_injective marked (action_injective s p), him]
      exact hk
    · intro t ht u huL
      have htL : φ t ∈ L := (Finset.mem_filter.mp ht).2
      have hne : φ t ≠ u := fun heq => huL (heq ▸ htL)
      have hex : ∃ i, φ t i ≠ u i := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      obtain ⟨i, hi⟩ := hex
      refine ⟨i, ?_⟩
      simp [b, φ, hi]
  · rintro ⟨s, b, marked, ⟨hpb, hsub, hk, hclause⟩, hdec⟩
    obtain ⟨p, hp⟩ := (permBits_iff b).mp hpb
    let φ : T → T := fun t i => p i (t (s i))
    have hU : U = M.image φ := hdec.symm.trans (decode_eq_image M s b p hp)
    refine ⟨⟨s, p, hU⟩, ?_⟩
    have him_sub : marked.image φ ⊆ U ∩ L := by
      rw [hU]
      intro u hu
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
      refine Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem φ (hsub ht), ?_⟩
      by_contra hnotL
      obtain ⟨i, hi⟩ := hclause t ht (φ t) hnotL
      have htrue : b i (t (s i)) (φ t i) = true := (hp i (t (s i)) (φ t i)).mpr rfl
      rw [htrue] at hi
      exact Bool.noConfusion hi
    calc k ≤ marked.card := hk
      _ = (marked.image φ).card := (Finset.card_image_of_injective marked (action_injective s p)).symm
      _ ≤ (U ∩ L).card := Finset.card_le_card him_sub

end OMA.S_mo_239160

theorem OMA.solution : type_of% @OMA.S_mo_239160.main := OMA.S_mo_239160.solution_aux
