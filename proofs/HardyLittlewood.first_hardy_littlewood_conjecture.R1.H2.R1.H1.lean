import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1_H2_R1

-- Step HardyLittlewood.first_hardy_littlewood_conjecture.R1.H2.R1.H1

open HardyLittlewood Filter

lemma OMA.hl_range_comp {k : ℕ} {β : Type*} (f g : Fin k.succ → ℕ)
    (h : Set.range f = Set.range g) (φ : ℕ → β) :
    Set.range (fun i => φ (f i)) = Set.range (fun i => φ (g i)) := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    have hm : f i ∈ Set.range g := h ▸ Set.mem_range_self i
    obtain ⟨j, hj⟩ := hm
    exact ⟨j, by simp only [hj]⟩
  · rintro ⟨i, rfl⟩
    have hm : g i ∈ Set.range f := h.symm ▸ Set.mem_range_self i
    obtain ⟨j, hj⟩ := hm
    exact ⟨j, by simp only [hj]⟩

lemma OMA.hl_forall_iff {k : ℕ} (f g : Fin k.succ → ℕ)
    (h : Set.range f = Set.range g) (P : ℕ → Prop) :
    (∀ i, P (f i)) ↔ (∀ i, P (g i)) := by
  constructor
  · intro hf i
    have hm : g i ∈ Set.range f := h.symm ▸ Set.mem_range_self i
    obtain ⟨j, hj⟩ := hm
    rw [← hj]
    exact hf j
  · intro hg i
    have hm : f i ∈ Set.range g := h ▸ Set.mem_range_self i
    obtain ⟨j, hj⟩ := hm
    rw [← hj]
    exact hg j

lemma OMA.hl_surj_iff {k : ℕ} {β : Type*} (f g : Fin k.succ → ℕ)
    (h : Set.range f = Set.range g) (φ : ℕ → β) :
    Function.Surjective (fun i => φ (f i)) ↔ Function.Surjective (fun i => φ (g i)) := by
  rw [← Set.range_eq_univ, ← Set.range_eq_univ, OMA.hl_range_comp f g h φ]

lemma OMA.hl_pos {k : ℕ} (f : Fin k.succ → ℕ) (h0 : f 0 = 0) (hinj : Function.Injective f)
    (i : Fin k.succ) (hi : i ≠ 0) : 0 < f i := by
  rcases Nat.eq_zero_or_pos (f i) with h | h
  · exact absurd (hinj (h.trans h0.symm)) hi
  · exact h

lemma OMA.hl_adm_iff {k : ℕ} (f g : Fin k.succ → ℕ)
    (h : Set.range f = Set.range g)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hfi : Function.Injective f) (hgi : Function.Injective g)
    (hfe : ∀ i ≠ 0, Even (f i)) (hge : ∀ i ≠ 0, Even (g i)) (p : ℕ) :
    IsAdmissiblePrimeConstellation f p ↔ IsAdmissiblePrimeConstellation g p := by
  unfold IsAdmissiblePrimeConstellation IsPrimeConstellation
  have hA : (∀ i ≠ 0, 0 < f i ∧ Even (f i)) :=
    fun i hi => ⟨OMA.hl_pos f hf0 hfi i hi, hfe i hi⟩
  have hB : (∀ i ≠ 0, 0 < g i ∧ Even (g i)) :=
    fun i hi => ⟨OMA.hl_pos g hg0 hgi i hi, hge i hi⟩
  have hP := OMA.hl_forall_iff f g h (fun x => (p + x).Prime)
  constructor
  · rintro ⟨⟨_, _, h3⟩, h4⟩
    refine ⟨⟨hg0, hB, hP.mp h3⟩, fun q hq hs => ?_⟩
    exact h4 q hq ((OMA.hl_surj_iff f g h (fun x : ℕ => (p : ZMod q) + (x : ZMod q))).mpr hs)
  · rintro ⟨⟨_, _, h3⟩, h4⟩
    refine ⟨⟨hf0, hA, hP.mpr h3⟩, fun q hq hs => ?_⟩
    exact h4 q hq ((OMA.hl_surj_iff f g h (fun x : ℕ => (p : ZMod q) + (x : ZMod q))).mp hs)

theorem OMA.solution :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R1_H2_R1.H1 := by
  intro H k m hm0 heven hinj hadm ε hε
  have hcard : (Finset.univ.image m).card = k.succ := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  set e := (Finset.univ.image m).orderEmbOfFin hcard with he
  let m' : Fin k.succ → ℕ := fun i => e i
  have hrange : Set.range m' = Set.range m := by
    have h1 : Set.range m' = ((Finset.univ.image m : Finset ℕ) : Set ℕ) :=
      Finset.range_orderEmbOfFin _ hcard
    rw [h1, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hinj' : Function.Injective m' := e.injective
  have hmono : StrictMono m' := e.strictMono
  clear_value m'
  have hm0' : m' 0 = 0 := by
    have h0mem : (0 : ℕ) ∈ Set.range m' := hrange ▸ ⟨0, hm0⟩
    obtain ⟨j, hj⟩ := h0mem
    have hle : m' 0 ≤ m' j := hmono.monotone (Fin.zero_le j)
    omega
  have heven' : ∀ i ≠ 0, Even (m' i) := by
    intro i hi
    have hmem : m' i ∈ Set.range m := hrange ▸ Set.mem_range_self i
    obtain ⟨j, hj⟩ := hmem
    by_cases hj0 : j = 0
    · subst hj0
      exact absurd (hinj' (hj.symm.trans (hm0.trans hm0'.symm))) hi
    · rw [← hj]
      exact heven j hj0
  have hres : ∀ q : ℕ, Nat.numResidues q m' = Nat.numResidues q m := by
    intro q
    unfold Nat.numResidues
    rw [OMA.hl_range_comp m' m hrange (fun x : ℕ => (x : ZMod q))]
  have hpred : IsAdmissiblePrimeConstellation m' = IsAdmissiblePrimeConstellation m := by
    funext p
    exact propext (OMA.hl_adm_iff m' m hrange hm0' hm0 hinj' hinj heven' heven p)
  have hcount : ∀ n : ℕ, Nat.primeTupleCounting m' n = Nat.primeTupleCounting m n := by
    intro n
    unfold Nat.primeTupleCounting
    congr 1
  have hlt : ∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, Nat.numResidues q m' < q := by
    intro q
    refine (hres q).trans_lt ?_
    have hq0 : NeZero (q : ℕ) := ⟨q.2.1.ne_zero⟩
    have hns := hadm q
    have hne : Set.range (fun i => (m i : ZMod q)) ≠ Set.univ := by
      intro hu
      exact hns (Set.range_eq_univ.mp hu)
    have hss : Set.range (fun i => (m i : ZMod q)) ⊂ Set.univ :=
      Set.ssubset_univ_iff.mpr hne
    have h2 := Set.ncard_lt_ncard hss Set.finite_univ
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card] at h2
    exact h2
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨S, hS⟩ := H m' hm0' hmono heven' hlt j
  filter_upwards [Filter.eventually_ge_atTop S] with s hs
  obtain ⟨N, hN⟩ := hS s hs
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  simp only [hcount, hres] at h1
  rw [Real.dist_eq]
  exact lt_of_le_of_lt h1 hj
