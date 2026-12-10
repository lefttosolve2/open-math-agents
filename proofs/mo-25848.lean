import OMAStatements.S_mo_25848

open OMA.S_mo_25848

namespace OMA.P_mo_25848

def C {X : Type*} [MetricSpace X] (K : Set X) (S : ℕ → Set X) (x y : X) (L : NNReal)
    (i : ℕ × Finset Time) : Set (Time → X) :=
  {f | (∀ t, f t ∈ K) ∧ f start = x ∧ f finish = y ∧ (∀ t ∈ i.2, f t ∈ S i.1) ∧
    ∀ s ∈ i.2, ∀ t ∈ i.2, dist (f s) (f t) ≤ (L : ℝ) * dist s t}

lemma C_closed {X : Type*} [MetricSpace X] (K : Set X) (hK : IsClosed K) (S : ℕ → Set X)
    (hS : ∀ n, IsClosed (S n)) (x y : X) (L : NNReal) (i : ℕ × Finset Time) :
    IsClosed (C K S x y L i) := by
  have e : C K S x y L i = (⋂ t, {f : Time → X | f t ∈ K}) ∩ {f | f start = x} ∩
      {f | f finish = y} ∩ (⋂ t ∈ i.2, {f | f t ∈ S i.1}) ∩
      (⋂ s ∈ i.2, ⋂ t ∈ i.2, {f | dist (f s) (f t) ≤ (L : ℝ) * dist s t}) := by
    ext f
    simp only [C, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, and_assoc]
  rw [e]
  refine ((((isClosed_iInter fun t => hK.preimage (continuous_apply t)).inter
    (isClosed_eq (continuous_apply _) continuous_const)).inter
    (isClosed_eq (continuous_apply _) continuous_const)).inter
    (isClosed_biInter fun t _ => (hS i.1).preimage (continuous_apply t))).inter
    (isClosed_biInter fun s _ => isClosed_biInter fun t _ =>
      isClosed_le ((continuous_apply s).dist (continuous_apply t)) continuous_const)

lemma part1 {X : Type*} [MetricSpace X] (K : Set X) (hK : IsCompact K) (S : ℕ → Set X)
    (hS : ∀ n, IsClosed (S n)) (hA : Antitone S) (hSK : ∀ n, S n ⊆ K) (x y : X)
    (L : NNReal) : Fits (⋂ n, S n) x y L ↔ ∀ n T, Test (S n) x y L T := by
  constructor
  · rintro ⟨f, hx, hy, hf, hL⟩ n T
    exact ⟨fun t => f t, hx, hy, fun t => Set.mem_iInter.mp (hf t) n, fun s t => hL s t⟩
  · intro H
    have hdir : Directed (· ⊇ ·) (fun i => C K S x y L i) := by
        intro i j
        refine ⟨(max i.1 j.1, i.2 ∪ j.2), ?_, ?_⟩
        · rintro f ⟨h1, h2, h3, h4, h5⟩
          exact ⟨h1, h2, h3, fun t ht => hA (le_max_left _ _) (h4 t (Finset.mem_union_left _ ht)),
            fun s hs t ht => h5 s (Finset.mem_union_left _ hs) t (Finset.mem_union_left _ ht)⟩
        · rintro f ⟨h1, h2, h3, h4, h5⟩
          exact ⟨h1, h2, h3, fun t ht => hA (le_max_right _ _) (h4 t (Finset.mem_union_right _ ht)),
            fun s hs t ht => h5 s (Finset.mem_union_right _ hs) t (Finset.mem_union_right _ ht)⟩
    have hne : ∀ i, (C K S x y L i).Nonempty := by
        rintro ⟨n, T⟩
        obtain ⟨p, hx, hy, hp, hL⟩ := H n T
        have hxK : x ∈ K := hx ▸ hSK n (hp _)
        classical
        refine ⟨fun t => if h : t ∈ insert start (insert finish T) then
          p ⟨t, Finset.mem_coe.mpr h⟩ else x, ?_, ?_, ?_, ?_, ?_⟩
        · intro t
          dsimp only
          split_ifs with h
          · exact hSK n (hp _)
          · exact hxK
        · dsimp only
          rw [dif_pos (by simp)]
          exact hx
        · dsimp only
          rw [dif_pos (by simp)]
          exact hy
        · intro t ht
          dsimp only at ht ⊢
          rw [dif_pos (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht))]
          exact hp _
        · intro s hs t ht
          dsimp only at hs ht ⊢
          rw [dif_pos (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs)),
            dif_pos (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht))]
          exact hL _ _
    have hcpt : ∀ i, IsCompact (C K S x y L i) := by
        intro i
        exact IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => hK)
          (C_closed K hK.isClosed S hS x y L i) (fun f hf => Set.mem_univ_pi.mpr hf.1)
    obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun i => C K S x y L i) hdir hne hcpt (fun i => C_closed K hK.isClosed S hS x y L i)
    rw [Set.mem_iInter] at hf
    refine ⟨f, (hf (0, ∅)).2.1, (hf (0, ∅)).2.2.1, fun t => Set.mem_iInter.mpr fun n =>
      (hf (n, {t})).2.2.2.1 t (by simp), fun s t =>
      (hf (0, {s, t})).2.2.2.2 s (by simp) t (by simp)⟩

lemma square_closed : IsClosed square := by
  have e : square = ⋂ i, (fun p : Plane => p i) ⁻¹' Set.Icc (0 : ℝ) 1 := by
    ext p
    simp [square]
  rw [e]
  exact isClosed_iInter fun i =>
    isClosed_Icc.preimage (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) i)

lemma square_compact : IsCompact square :=
  IsCompact.of_isClosed_subset
    ((isCompact_univ_pi fun _ : Fin 2 => isCompact_Icc (a := (0 : ℝ)) (b := 1)).image
      (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 => ℝ)))
    square_closed (fun p hp => ⟨WithLp.ofLp p, fun i _ => hp i, rfl⟩)

lemma stage_closed (n : ℕ) : IsClosed (stage n) := by
  refine IsClosed.sdiff square_closed (isOpen_iUnion fun k => isOpen_iUnion fun a =>
    isOpen_iUnion fun b => ?_)
  exact (isOpen_Ioo.preimage (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 0)).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 1))

lemma stage_anti : Antitone stage := by
  intro n m hnm p hp
  refine ⟨hp.1, fun h => hp.2 ?_⟩
  simp only [Set.mem_iUnion] at h ⊢
  obtain ⟨k, a, b, hab⟩ := h
  exact ⟨⟨k, lt_of_lt_of_le k.2 hnm⟩, a, b, hab⟩

end OMA.P_mo_25848

theorem OMA.solution : type_of% @OMA.S_mo_25848.main := by
  refine ⟨fun K hK S hS hA hSK x y L => OMA.P_mo_25848.part1 K hK S hS hA hSK x y L,
    fun x y L => ?_⟩
  exact OMA.P_mo_25848.part1 square OMA.P_mo_25848.square_compact stage
    OMA.P_mo_25848.stage_closed OMA.P_mo_25848.stage_anti (fun n => Set.sdiff_subset) x y L
