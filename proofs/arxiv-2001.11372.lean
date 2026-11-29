import OMAStatements.S_arxiv_2001_11372

namespace OMA.S_arxiv_2001_11372

/-- Linear extension of the product order on a finite set of cells, with labels `1..card`. -/
def LinExt (S : Finset (ℕ × ℕ)) (t : ℕ × ℕ → ℕ) : Prop :=
  Set.InjOn t S ∧ (∀ c ∈ S, 1 ≤ t c ∧ t c ≤ S.card) ∧ ∀ a ∈ S, ∀ b ∈ S, a < b → t a < t b

/-- One elementary transposition on labellings of all cells, landing in a linear extension. -/
def StepG (S : Finset (ℕ × ℕ)) (t t' : ℕ × ℕ → ℕ) : Prop :=
  LinExt S t' ∧ ∃ i : ℕ, 1 ≤ i ∧ i + 1 ≤ S.card ∧ ∀ c, t' c = Equiv.swap i (i + 1) (t c)

theorem linExt_surj {S : Finset (ℕ × ℕ)} {t : ℕ × ℕ → ℕ} (h : LinExt S t) (k : ℕ)
    (hk1 : 1 ≤ k) (hk2 : k ≤ S.card) : ∃ c ∈ S, t c = k := by
  have himg : S.image t = Finset.Icc 1 S.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_Icc.2 (h.2.1 c hc)
    · rw [Finset.card_image_of_injOn h.1]; simp
  have : k ∈ S.image t := by rw [himg]; exact Finset.mem_Icc.2 ⟨hk1, hk2⟩
  simpa using this

theorem bubble (S : Finset (ℕ × ℕ)) (β : ℕ × ℕ) (hβ : β ∈ S) (hmax : ∀ b ∈ S, ¬ β < b) :
    ∀ d : ℕ, ∀ t : ℕ × ℕ → ℕ, LinExt S t → S.card - t β = d →
      ∃ t1, Relation.ReflTransGen (StepG S) t t1 ∧ LinExt S t1 ∧ t1 β = S.card := by
  intro d
  induction d with
  | zero =>
    intro t ht hd
    exact ⟨t, Relation.ReflTransGen.refl, ht, by have := ht.2.1 β hβ; omega⟩
  | succ d ih =>
    intro t ht hd
    have hr := ht.2.1 β hβ
    obtain ⟨k, hk⟩ : ∃ k, t β = k := ⟨_, rfl⟩
    rw [hk] at hd hr
    have hstep : LinExt S (fun c => Equiv.swap k (k + 1) (t c)) := by
      refine ⟨?_, ?_, ?_⟩
      · intro x hx y hy hxy
        exact ht.1 hx hy ((Equiv.swap k (k + 1)).injective hxy)
      · intro c hc
        have := ht.2.1 c hc
        show 1 ≤ Equiv.swap k (k + 1) (t c) ∧ Equiv.swap k (k + 1) (t c) ≤ S.card
        rw [Equiv.swap_apply_def]
        split_ifs <;> omega
      · intro a ha b hb hab
        have h1 := ht.2.2 a ha b hb hab
        by_cases hak : t a = k
        · have : a = β := ht.1 ha hβ (hak.trans hk.symm)
          exact absurd (this ▸ hab) (hmax b hb)
        · show Equiv.swap k (k + 1) (t a) < Equiv.swap k (k + 1) (t b)
          rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
          split_ifs <;> omega
    obtain ⟨t1, h1, h2, h3⟩ := ih _ hstep (by
      show S.card - Equiv.swap k (k + 1) (t β) = d
      rw [hk, Equiv.swap_apply_left]; omega)
    exact ⟨t1, Relation.ReflTransGen.head ⟨hstep, k, hr.1, by omega, fun c => rfl⟩ h1, h2, h3⟩

theorem linExt_erase {S : Finset (ℕ × ℕ)} {β : ℕ × ℕ} (hβ : β ∈ S) {t : ℕ × ℕ → ℕ}
    (h : LinExt S t) (htβ : t β = S.card) : LinExt (S.erase β) t := by
  refine ⟨fun x hx y hy => h.1 (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy), ?_,
    fun a ha b hb => h.2.2 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)⟩
  intro c hc
  have hcS := Finset.mem_of_mem_erase hc
  have := h.2.1 c hcS
  have hne : t c ≠ t β := fun e => (Finset.ne_of_mem_erase hc) (h.1 hcS hβ e)
  rw [Finset.card_erase_of_mem hβ]
  omega

theorem linExt_insert {S : Finset (ℕ × ℕ)} {β : ℕ × ℕ} (hβ : β ∈ S)
    (hmax : ∀ b ∈ S, ¬ β < b) {t : ℕ × ℕ → ℕ}
    (h : LinExt (S.erase β) t) (htβ : t β = S.card) : LinExt S t := by
  have hcard := Finset.card_erase_of_mem hβ
  have hpos : 0 < S.card := Finset.card_pos.2 ⟨β, hβ⟩
  have hlt : ∀ c ∈ S, c ≠ β → 1 ≤ t c ∧ t c < S.card := by
    intro c hc hne
    have := h.2.1 c (Finset.mem_erase.2 ⟨hne, hc⟩)
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy hxy
    by_cases hxβ : x = β
    · by_cases hyβ : y = β
      · rw [hxβ, hyβ]
      · have := hlt y hy hyβ
        rw [hxβ] at hxy; omega
    · by_cases hyβ : y = β
      · have := hlt x hx hxβ
        rw [hyβ] at hxy; omega
      · exact h.1 (Finset.mem_erase.2 ⟨hxβ, hx⟩) (Finset.mem_erase.2 ⟨hyβ, hy⟩) hxy
  · intro c hc
    by_cases hcβ : c = β
    · rw [hcβ, htβ]; omega
    · have := hlt c hc hcβ; omega
  · intro a ha b hb hab
    have haβ : a ≠ β := fun e => hmax b hb (e ▸ hab)
    by_cases hbβ : b = β
    · have := hlt a ha haβ
      rw [hbβ, htβ]; omega
    · exact h.2.2 a (Finset.mem_erase.2 ⟨haβ, ha⟩) b (Finset.mem_erase.2 ⟨hbβ, hb⟩) hab

theorem lift_chain {S : Finset (ℕ × ℕ)} {β : ℕ × ℕ} (hβ : β ∈ S)
    (hmax : ∀ b ∈ S, ¬ β < b) {t u : ℕ × ℕ → ℕ}
    (h : Relation.ReflTransGen (StepG (S.erase β)) t u) (htβ : t β = S.card) :
    Relation.ReflTransGen (StepG S) t u ∧ u β = S.card := by
  have hcard := Finset.card_erase_of_mem hβ
  induction h with
  | refl => exact ⟨Relation.ReflTransGen.refl, htβ⟩
  | @tail b c _ hstep ih =>
    obtain ⟨ih1, ih2⟩ := ih
    obtain ⟨hl, i, hi1, hi2, hi⟩ := hstep
    have hcβ : c β = S.card := by
      rw [hi β, ih2, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    exact ⟨Relation.ReflTransGen.tail ih1 ⟨linExt_insert hβ hmax hl hcβ, i, hi1, by omega, hi⟩,
      hcβ⟩

theorem connected : ∀ n : ℕ, ∀ S : Finset (ℕ × ℕ), S.card = n → ∀ t t' : ℕ × ℕ → ℕ,
    LinExt S t → LinExt S t' →
      ∃ u, Relation.ReflTransGen (StepG S) t u ∧ ∀ c ∈ S, u c = t' c := by
  intro n
  induction n with
  | zero =>
    intro S hS t t' _ _
    refine ⟨t, Relation.ReflTransGen.refl, ?_⟩
    intro c hc
    rw [Finset.card_eq_zero.1 hS] at hc
    simp at hc
  | succ n ih =>
    intro S hS t t' ht ht'
    obtain ⟨β, hβ, hβn⟩ := linExt_surj ht' S.card (by omega) le_rfl
    have hmax : ∀ b ∈ S, ¬ β < b := by
      intro b hb hlt
      have h1 := ht'.2.2 β hβ b hb hlt
      have h2 := ht'.2.1 b hb
      omega
    obtain ⟨t1, h1, h2, h3⟩ := bubble S β hβ hmax _ t ht rfl
    have hcard : (S.erase β).card = n := by rw [Finset.card_erase_of_mem hβ]; omega
    obtain ⟨u, hu1, hu2⟩ := ih (S.erase β) hcard t1 t' (linExt_erase hβ h2 h3)
      (linExt_erase hβ ht' hβn)
    obtain ⟨hl1, hl2⟩ := lift_chain hβ hmax hu1 h3
    refine ⟨u, h1.trans hl1, ?_⟩
    intro c hc
    by_cases hcβ : c = β
    · rw [hcβ, hl2, hβn]
    · exact hu2 c (Finset.mem_erase.2 ⟨hcβ, hc⟩)

/-- Extension of a tableau by zero. -/
noncomputable def ext (lam mu : YoungDiagram) (t : skewCells lam mu → ℕ) : ℕ × ℕ → ℕ :=
  fun c => if h : c ∈ skewCells lam mu then t ⟨c, h⟩ else 0

theorem ext_apply (lam mu : YoungDiagram) (t : skewCells lam mu → ℕ) (c : ℕ × ℕ)
    (h : c ∈ skewCells lam mu) : ext lam mu t c = t ⟨c, h⟩ := by
  unfold ext; rw [dif_pos h]

theorem linExt_ext (lam mu : YoungDiagram) (t : skewCells lam mu → ℕ)
    (ht : IsStandard lam mu t) : LinExt (skewCells lam mu) (ext lam mu t) := by
  obtain ⟨hb, hrow, hcol⟩ := ht
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [ext_apply _ _ _ _ hx, ext_apply _ _ _ _ hy] at hxy
    have := hb.injOn (Set.mem_univ _) (Set.mem_univ _) hxy
    exact congrArg Subtype.val this
  · intro c hc
    rw [ext_apply _ _ _ _ hc]
    exact hb.mapsTo (Set.mem_univ _)
  · rintro ⟨i, j⟩ ha ⟨i', j'⟩ hb' hab
    rw [ext_apply _ _ _ _ ha, ext_apply _ _ _ _ hb']
    have hle : i ≤ i' ∧ j ≤ j' := Prod.mk_le_mk.1 hab.le
    have hne : ¬ (i = i' ∧ j = j') := by
      rintro ⟨rfl, rfl⟩; exact lt_irrefl _ hab
    have ha' := Finset.mem_sdiff.1 ha
    have hb'' := Finset.mem_sdiff.1 hb'
    have hm : (i, j') ∈ skewCells lam mu := by
      refine Finset.mem_sdiff.2 ⟨?_, ?_⟩
      · exact (YoungDiagram.mem_cells _).2
          (lam.up_left_mem hle.1 le_rfl ((YoungDiagram.mem_cells _).1 hb''.1))
      · intro hmu
        exact ha'.2 ((YoungDiagram.mem_cells _).2
          (mu.up_left_mem le_rfl hle.2 ((YoungDiagram.mem_cells _).1 hmu)))
    have e2 : t ⟨(i, j'), hm⟩ ≤ t ⟨(i', j'), hb'⟩ := by
      rcases hle.1.eq_or_lt with h | h
      · subst h; exact le_rfl
      · exact (hcol ⟨(i, j'), hm⟩ ⟨(i', j'), hb'⟩ rfl h).le
    rcases hle.2.eq_or_lt with h | h
    · rcases hle.1.eq_or_lt with h' | h'
      · exact absurd ⟨h', h⟩ hne
      · subst h
        exact hcol ⟨(i, j), ha⟩ ⟨(i', j), hb'⟩ rfl h'
    · exact lt_of_lt_of_le (hrow ⟨(i, j), ha⟩ ⟨(i, j'), hm⟩ rfl h) e2

theorem standard_restrict (lam mu : YoungDiagram) (g : ℕ × ℕ → ℕ)
    (hg : LinExt (skewCells lam mu) g) : IsStandard lam mu (fun c => g c.1) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro c _
    exact hg.2.1 c.1 c.2
  · intro x _ y _ hxy
    exact Subtype.ext (hg.1 x.2 y.2 hxy)
  · intro k hk
    obtain ⟨c, hc, hck⟩ := linExt_surj hg k hk.1 hk.2
    exact ⟨⟨c, hc⟩, Set.mem_univ _, hck⟩
  · intro c d h1 h2
    refine hg.2.2 c.1 c.2 d.1 d.2 (lt_of_le_of_ne (Prod.le_def.2 ⟨h1.le, h2.le⟩) ?_)
    intro e; rw [e] at h2; exact lt_irrefl _ h2
  · intro c d h1 h2
    refine hg.2.2 c.1 c.2 d.1 d.2 (lt_of_le_of_ne (Prod.le_def.2 ⟨h2.le, h1.le⟩) ?_)
    intro e; rw [e] at h2; exact lt_irrefl _ h2

end OMA.S_arxiv_2001_11372

open OMA.S_arxiv_2001_11372 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2001_11372.main := by
  intro lam mu _ t t' ht ht'
  obtain ⟨u, hu1, hu2⟩ := connected _ (skewCells lam mu) rfl _ _
    (linExt_ext lam mu t ht) (linExt_ext lam mu t' ht')
  have key : Relation.ReflTransGen (Step lam mu) _ _ := hu1.lift
    (fun (g : ℕ × ℕ → ℕ) (c : skewCells lam mu) => g c.1)
    (fun a b hab => ⟨standard_restrict lam mu b hab.1, by
      obtain ⟨i, h1, h2, h3⟩ := hab.2
      exact ⟨i, h1, h2, fun c => h3 c.1⟩⟩)
  have e1 : (fun c : skewCells lam mu => ext lam mu t c.1) = t := by
    funext c; exact ext_apply lam mu t c.1 c.2
  have e2 : (fun c : skewCells lam mu => u c.1) = t' := by
    funext c; rw [hu2 c.1 c.2]; exact ext_apply lam mu t' c.1 c.2
  exact e1 ▸ e2 ▸ key
