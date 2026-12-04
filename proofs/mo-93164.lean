import OMAStatements.S_mo_93164

namespace OMA.S_mo_93164

lemma rem_le {μ ν : YoungDiagram} {b : ℕ × ℕ} (h : Removes μ ν b) : ν ≤ μ := by
  intro c hc
  change c ∈ ν.cells at hc
  rw [h.2] at hc
  exact (Finset.mem_erase.mp hc).2

lemma rem_card {μ ν : YoungDiagram} {b : ℕ × ℕ} (h : Removes μ ν b) :
    ν.card + 1 = μ.card := by
  change ν.cells.card + 1 = μ.cells.card
  rw [h.2, Finset.card_erase_of_mem h.1]
  have hh : 0 < μ.cells.card := Finset.card_pos.mpr ⟨b, h.1⟩
  omega

lemma rem_lt {μ ν : YoungDiagram} {b : ℕ × ℕ} (h : Removes μ ν b) : ν.card < μ.card := by
  have := rem_card h
  omega

lemma rem_notMem {μ ν : YoungDiagram} {b : ℕ × ℕ} (h : Removes μ ν b) : b ∉ ν := by
  change b ∉ ν.cells
  rw [h.2]
  exact Finset.notMem_erase b _

lemma card_zero_iff (μ : YoungDiagram) : μ.card = 0 ↔ μ = ⊥ := by
  rw [YoungDiagram.ext_iff, YoungDiagram.cells_bot, Finset.card_eq_zero]

lemma exists_rem (μ : YoungDiagram) (h : μ ≠ ⊥) : ∃ ν b, Removes μ ν b := by
  have hn : μ.cells.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero ((card_zero_iff μ).not.mpr h))
  obtain ⟨b, hb, hm⟩ := Finset.exists_max_image μ.cells (fun c => c.1 + c.2) hn
  refine ⟨⟨μ.cells.erase b, ?_⟩, b, hb, rfl⟩
  intro x y hxy hx
  change x ∈ μ.cells.erase b at hx
  change y ∈ μ.cells.erase b
  obtain ⟨hxb, hxm⟩ := Finset.mem_erase.mp hx
  have hy : y ∈ μ.cells := μ.isLowerSet hxy hxm
  refine Finset.mem_erase.mpr ⟨?_, hy⟩
  intro hyb
  subst b
  have hh := hm x hxm
  have h₁ : y.1 ≤ x.1 := hxy.1
  have h₂ : y.2 ≤ x.2 := hxy.2
  exact hxb (Prod.ext (by omega) (by omega))

lemma step_exists (S : Finset ℕ) (μ : YoungDiagram)
    (g : ∀ ν : YoungDiagram, ν.card < μ.card → ℤ) (h : μ ≠ ⊥) :
    ∃ a, IsGreatest {z : ℤ | ∃ (ν : YoungDiagram) (b : ℕ × ℕ) (hr : Removes μ ν b),
        z = g ν (rem_lt hr) + contribution S μ.card b} a := by
  classical
  let bs := μ.cells.filter (fun b => ∃ ν, Removes μ ν b)
  have hb (b : ℕ × ℕ) : b ∈ bs ↔ ∃ ν, Removes μ ν b := by
    simp only [bs, Finset.mem_filter]
    exact ⟨And.right, fun ⟨ν, hr⟩ => ⟨hr.1, ν, hr⟩⟩
  have hn : bs.Nonempty := by
    obtain ⟨ν, b, hr⟩ := exists_rem μ h
    exact ⟨b, (hb b).2 ⟨ν, hr⟩⟩
  let f (b : ℕ × ℕ) := if e : ∃ ν, Removes μ ν b then
      g e.choose (rem_lt e.choose_spec) + contribution S μ.card b else 0
  have hf {ν b} (hr : Removes μ ν b) : f b = g ν (rem_lt hr) + contribution S μ.card b := by
    have e : ∃ ν, Removes μ ν b := ⟨ν, hr⟩
    dsimp only [f]
    rw [dif_pos e]
    have he : e.choose = ν := YoungDiagram.ext (e.choose_spec.2.trans hr.2.symm)
    subst ν
    rfl
  obtain ⟨b, hbs, hm⟩ := Finset.exists_max_image bs f hn
  obtain ⟨ν, hr⟩ := (hb b).1 hbs
  refine ⟨f b, ⟨ν, b, hr, hf hr⟩, ?_⟩
  rintro z ⟨ν', b', hr', rfl⟩
  rw [← hf hr']
  exact hm b' ((hb b').2 ⟨ν', hr'⟩)

lemma values (S : Finset ℕ) : ∃ F : YoungDiagram → ℤ, F ⊥ = 0 ∧ ∀ μ : YoungDiagram, μ ≠ ⊥ →
    IsGreatest {z : ℤ | ∃ ν b, Removes μ ν b ∧ z = F ν + contribution S μ.card b} (F μ) := by
  classical
  let step (μ : YoungDiagram) (g : ∀ ν : YoungDiagram, ν.card < μ.card → ℤ) : ℤ :=
    if h : μ = ⊥ then 0 else (step_exists S μ g h).choose
  let wf := (measure (fun μ : YoungDiagram => μ.card)).wf
  let F : YoungDiagram → ℤ := wf.fix step
  have hfix (μ : YoungDiagram) : F μ = step μ (fun ν _ => F ν) := by
    exact WellFounded.fix_eq wf step μ
  refine ⟨F, ?_, ?_⟩
  · rw [hfix]
    simp [step]
  · intro μ h
    rw [hfix μ]
    simpa only [step, dif_neg h, exists_prop] using (step_exists S μ (fun ν _ => F ν) h).choose_spec

lemma path (S : Finset ℕ) (F : YoungDiagram → ℤ)
    (hF : ∀ μ : YoungDiagram, μ ≠ ⊥ →
      IsGreatest {z : ℤ | ∃ ν b, Removes μ ν b ∧ z = F ν + contribution S μ.card b} (F μ)) :
    ∀ μ : YoungDiagram, ∃ D : ℕ → YoungDiagram, D 0 = ⊥ ∧ D μ.card = μ ∧ Monotone D ∧
      ∀ i < μ.card, ∃ b, Removes (D (i + 1)) (D i) b ∧
        F (D (i + 1)) = F (D i) + contribution S (i + 1) b := by
  intro μ
  induction μ using (measure (fun μ : YoungDiagram => μ.card)).wf.induction with
  | h μ ih =>
    by_cases h : μ = ⊥
    · subst μ
      refine ⟨fun _ => ⊥, rfl, rfl, fun _ _ _ => le_rfl, ?_⟩
      intro i hi
      exact (Nat.not_lt_zero _ hi).elim
    obtain ⟨ν, b, hr, he⟩ := (hF μ h).1
    obtain ⟨D, h0, ht, hm, hs⟩ := ih ν (rem_lt hr)
    have hc := rem_card hr
    have hlt := rem_lt hr
    let E (i : ℕ) := if i ≤ ν.card then D i else μ
    have hm' : Monotone E := by
      intro i j hij
      by_cases hj : j ≤ ν.card
      · simpa only [E, if_pos hj, if_pos (hij.trans hj)] using hm hij
      · simp only [E, if_neg hj]
        split
        · exact ((hm ‹i ≤ ν.card›).trans_eq ht).trans (rem_le hr)
        · exact le_rfl
    refine ⟨E, by simpa [E] using h0, by simp [E, not_le.mpr hlt], hm', ?_⟩
    intro i hi
    by_cases hil : i < ν.card
    · simpa only [E, if_pos (Nat.succ_le_of_lt hil), if_pos hil.le] using hs i hil
    · have hie : i = ν.card := by omega
      subst i
      refine ⟨b, ?_, ?_⟩
      · simpa only [E, if_pos le_rfl, if_neg (Nat.not_succ_le_self _), ht] using hr
      · simpa only [E, if_pos le_rfl, if_neg (Nat.not_succ_le_self _), ht, ← hc] using he

lemma from_path (μ : YoungDiagram) (D : ℕ → YoungDiagram) (h0 : D 0 = ⊥) (ht : D μ.card = μ)
    (hm : Monotone D) (b : Fin μ.card → ℕ × ℕ)
    (hs : ∀ k : Fin μ.card, Removes (D (k.val + 1)) (D k.val) (b k)) :
    ∃ T : StandardTableau μ, ∀ k, (T.val.symm k).val = b k := by
  classical
  let f (k : Fin μ.card) : Box μ :=
    ⟨b k, ht ▸ hm (Nat.succ_le_of_lt k.isLt) (hs k).1⟩
  have before (i j : Fin μ.card) (h : i < j) : b i ∈ D j.val :=
    hm (show i.val + 1 ≤ j.val from h) (hs i).1
  have ne (i j : Fin μ.card) (h : i < j) : b i ≠ b j := by
    intro he
    exact rem_notMem (hs j) (he ▸ before i j h)
  have hf : Function.Injective f := by
    intro i j he
    have hh : b i = b j := congrArg Subtype.val he
    rcases lt_trichotomy i j with h | h | h
    · exact (ne i j h hh).elim
    · exact h
    · exact (ne j i h hh.symm).elim
  have exists_label : ∀ n ≤ μ.card, ∀ c ∈ D n, ∃ i : Fin μ.card, b i = c := by
    intro n
    induction n with
    | zero =>
      intro _ c hc
      rw [h0] at hc
      exact (YoungDiagram.notMem_bot c hc).elim
    | succ n ih =>
      intro hn c hc
      let i : Fin μ.card := ⟨n, hn⟩
      by_cases h : b i = c
      · exact ⟨i, h⟩
      · apply ih (Nat.le_of_succ_le hn) c
        change c ∈ (D i.val).cells
        rw [(hs i).2]
        exact Finset.mem_erase.mpr ⟨Ne.symm h, hc⟩
  have hsur : Function.Surjective f := by
    intro c
    obtain ⟨i, hi⟩ := exists_label μ.card le_rfl c.val (by rw [ht]; exact c.property)
    exact ⟨i, Subtype.ext hi⟩
  let e : Fin μ.card ≃ Box μ := Equiv.ofBijective f ⟨hf, hsur⟩
  have horder (i j : Fin μ.card) (hij : f i ≤ f j) : i ≤ j := by
    by_contra! h
    have hle : b i ≤ b j := hij
    exact rem_notMem (hs i) ((D i.val).isLowerSet hle (before j i h))
  refine ⟨⟨e.symm, ?_⟩, fun _ => rfl⟩
  intro x y hxy
  apply horder
  change e (e.symm x) ≤ e (e.symm y)
  simpa only [Equiv.apply_symm_apply] using hxy

noncomputable def initialShape {μ : YoungDiagram} (T : StandardTableau μ) (i : ℕ) : YoungDiagram := by
  classical
  refine ⟨μ.cells.filter (fun b => ∃ hb : b ∈ μ, (T.val ⟨b, hb⟩).val < i), ?_⟩
  intro x y hxy hx
  obtain ⟨_, hxm, hxi⟩ := Finset.mem_filter.mp hx
  have hym : y ∈ μ := μ.isLowerSet hxy hxm
  have hyx : T.val ⟨y, hym⟩ ≤ T.val ⟨x, hxm⟩ := T.property hxy
  exact Finset.mem_filter.mpr ⟨hym, hym, lt_of_le_of_lt hyx hxi⟩

lemma initial_mem {μ : YoungDiagram} (T : StandardTableau μ) (i : ℕ) (c : ℕ × ℕ) :
    c ∈ initialShape T i ↔ ∃ hc : c ∈ μ, (T.val ⟨c, hc⟩).val < i := by
  classical
  change c ∈ μ.cells.filter _ ↔ _
  rw [Finset.mem_filter]
  exact ⟨And.right, fun ⟨hc, hi⟩ => ⟨hc, hc, hi⟩⟩

lemma initial_le {μ : YoungDiagram} (T : StandardTableau μ) (i : ℕ) : initialShape T i ≤ μ :=
  fun c hc => ((initial_mem T i c).mp hc).choose

lemma initial_zero {μ : YoungDiagram} (T : StandardTableau μ) : initialShape T 0 = ⊥ := by
  apply le_antisymm _ bot_le
  intro c hc
  obtain ⟨_, h⟩ := (initial_mem T 0 c).mp hc
  omega

lemma initial_full {μ : YoungDiagram} (T : StandardTableau μ) : initialShape T μ.card = μ := by
  apply le_antisymm (initial_le T _) _
  intro c hc
  exact (initial_mem T _ c).mpr ⟨hc, (T.val ⟨c, hc⟩).isLt⟩

lemma initial_rem {μ : YoungDiagram} (T : StandardTableau μ) (k : Fin μ.card) :
    Removes (initialShape T (k.val + 1)) (initialShape T k.val) (T.val.symm k).val := by
  let b := T.val.symm k
  have hbk : T.val b = k := T.val.apply_symm_apply k
  refine ⟨(initial_mem T _ b.val).2 ⟨b.property, ?_⟩, ?_⟩
  · change (T.val b).val < k.val + 1
    rw [hbk]
    omega
  · apply Finset.ext
    intro c
    rw [Finset.mem_erase]
    change c ∈ initialShape T k.val ↔ c ≠ b.val ∧ c ∈ initialShape T (k.val + 1)
    simp only [initial_mem]
    constructor
    · rintro ⟨hc, hlt⟩
      refine ⟨?_, hc, by omega⟩
      intro he
      have he' : (⟨c, hc⟩ : Box μ) = b := Subtype.ext he
      rw [he', hbk] at hlt
      exact (lt_irrefl _ hlt)
    · rintro ⟨hne, hc, hlt⟩
      refine ⟨hc, ?_⟩
      have hn : T.val ⟨c, hc⟩ ≠ k := by
        intro he
        have he' : (⟨c, hc⟩ : Box μ) = b := T.val.injective (he.trans hbk.symm)
        exact hne (congrArg Subtype.val he')
      have hn' : (T.val ⟨c, hc⟩).val ≠ k.val := fun hh => hn (Fin.ext hh)
      omega

lemma initial_card {μ : YoungDiagram} (T : StandardTableau μ) :
    ∀ i ≤ μ.card, (initialShape T i).card = i := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [initial_zero]
    rfl
  | succ i ih =>
    intro hi
    have hh := rem_card (initial_rem T ⟨i, hi⟩)
    change (initialShape T i).card + 1 = (initialShape T (i + 1)).card at hh
    rw [ih (Nat.le_of_succ_le hi)] at hh
    exact hh.symm

lemma sum_deltas (g : ℕ → ℤ) (n : ℕ) :
    (Finset.univ.sum fun k : Fin n => g (k.val + 1) - g k.val) = g n - g 0 := by
  rw [← Finset.sum_range (fun i => g (i + 1) - g i)]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; omega

lemma score_bound (S : Finset ℕ) (F : YoungDiagram → ℤ) (h0 : F ⊥ = 0)
    (hF : ∀ μ : YoungDiagram, μ ≠ ⊥ →
      IsGreatest {z : ℤ | ∃ ν b, Removes μ ν b ∧ z = F ν + contribution S μ.card b} (F μ))
    {μ : YoungDiagram} (U : StandardTableau μ) : score S U ≤ F μ := by
  have hh (k : Fin μ.card) : contribution S (k.val + 1) (U.val.symm k).val ≤
      F (initialShape U (k.val + 1)) - F (initialShape U k.val) := by
    have hc := initial_card U (k.val + 1) (Nat.succ_le_of_lt k.isLt)
    have hn : initialShape U (k.val + 1) ≠ ⊥ := by
      intro he
      have hzero := (card_zero_iff _).2 he
      omega
    have hle := (hF _ hn).2 (show F (initialShape U k.val) +
        contribution S (initialShape U (k.val + 1)).card (U.val.symm k).val ∈ _ from
      ⟨initialShape U k.val, (U.val.symm k).val, initial_rem U k, rfl⟩)
    rw [hc] at hle
    omega
  calc
    score S U ≤ Finset.univ.sum (fun k : Fin μ.card =>
        F (initialShape U (k.val + 1)) - F (initialShape U k.val)) := Finset.sum_le_sum fun k _ => hh k
    _ = F μ := by
      rw [sum_deltas (fun i => F (initialShape U i)), initial_zero, initial_full, h0, sub_zero]

end OMA.S_mo_93164

open OMA.S_mo_93164

theorem OMA.solution : type_of% @OMA.S_mo_93164.main := by
  classical
  intro shape S _
  obtain ⟨F, h0, hF⟩ := values S
  obtain ⟨D, hd0, hdt, hmono, hs⟩ := path S F hF shape
  have hs' (k : Fin shape.card) := hs k.val k.isLt
  choose b hb using hs'
  obtain ⟨T, hT⟩ := from_path shape D hd0 hdt hmono b (fun k => (hb k).1)
  refine ⟨F, h0, fun μ _ => hF μ, T, fun k => D k.val, hd0, hdt, ?_, ?_⟩
  · intro k
    change Removes (D (k.val + 1)) (D k.val) (T.val.symm k).val ∧
      F (D (k.val + 1)) = F (D k.val) + contribution S (k.val + 1) (T.val.symm k).val
    rw [hT k]
    exact hb k
  · intro U
    have hscore : score S T = F shape := by
      calc
        score S T = Finset.univ.sum (fun k : Fin shape.card =>
            F (D (k.val + 1)) - F (D k.val)) := by
          unfold score
          apply Finset.sum_congr rfl
          intro k _
          rw [hT k]
          have he := (hb k).2
          omega
        _ = F shape := by rw [sum_deltas (fun i => F (D i)), hdt, hd0, h0, sub_zero]
    rw [hscore]
    exact score_bound S F h0 hF U