import OMAStatements.S_arxiv_2610_05838

namespace OMA.X_arxiv_2610_05838

open Set

private abbrev Point := ℝ × ℝ

private def coord (h : Bool) : Point →ᵃ[ℝ] ℝ :=
  if h then (LinearMap.fst ℝ ℝ ℝ).toAffineMap else (LinearMap.snd ℝ ℝ ℝ).toAffineMap

private def place (h : Bool) (c : ℝ) : ℝ →ᵃ[ℝ] Point :=
  if h then (AffineMap.id ℝ ℝ).prod (AffineMap.const ℝ ℝ c)
  else (AffineMap.const ℝ ℝ c).prod (AffineMap.id ℝ ℝ)

private lemma coord_place (h : Bool) (c x : ℝ) : coord h (place h c x) = x := by
  cases h <;> rfl

private lemma other_place (h : Bool) (c x : ℝ) : coord (!h) (place h c x) = c := by
  cases h <;> rfl

private lemma place_coord {h : Bool} {c : ℝ} {p : Point} (hp : coord (!h) p = c) :
    place h c (coord h p) = p := by
  cases h <;> rcases p with ⟨x,y⟩
  · change x = c at hp
    subst c
    rfl
  · change y = c at hp
    subst c
    rfl

private abbrev low (h : Bool) (a b : Point) := min (coord h a) (coord h b)
private abbrev high (h : Bool) (a b : Point) := max (coord h a) (coord h b)

private lemma coord_mem {a b p : Point} (hp : p ∈ segment ℝ a b) (h : Bool) :
    coord h p ∈ Icc (low h a b) (high h a b) := by
  rw [← segment_eq_Icc', ← image_segment]
  exact ⟨p, hp, rfl⟩

private lemma segment_mem_of_coords {a b p : Point}
    (haxis : a.1 = b.1 ∨ a.2 = b.2)
    (hp : ∀ h : Bool, coord h p ∈ Icc (low h a b) (high h a b)) :
    p ∈ segment ℝ a b := by
  have go (h : Bool) (hfix : coord (!h) a = coord (!h) b) : p ∈ segment ℝ a b := by
    have hpfix := hp (!h)
    rw [show low (!h) a b = coord (!h) a by simp [hfix],
      show high (!h) a b = coord (!h) a by simp [hfix]] at hpfix
    have hpc : coord (!h) p = coord (!h) a := le_antisymm hpfix.2 hpfix.1
    let e := place h (coord (!h) a)
    have ha : e (coord h a) = a := place_coord rfl
    have hb : e (coord h b) = b := place_coord hfix.symm
    rw [← ha, ← hb, ← image_segment, segment_eq_Icc']
    exact ⟨coord h p, hp h, place_coord hpc⟩
  rcases haxis with h | h
  · exact go false h
  · exact go true h

private lemma open_mem_of_coords {h : Bool} {a b p : Point}
    (hab : coord (!h) a = coord (!h) b) (hpa : coord (!h) p = coord (!h) a)
    (hlo : low h a b < coord h p) (hhi : coord h p < high h a b) :
    p ∈ openSegment ℝ a b := by
  let e := place h (coord (!h) a)
  have ha : e (coord h a) = a := place_coord rfl
  have hb : e (coord h b) = b := place_coord hab.symm
  have hn : coord h a ≠ coord h b := by
    intro heq
    simp only [low, high, heq, min_self, max_self] at hlo hhi
    exact (hlo.trans hhi).false
  rw [← ha, ← hb, ← image_openSegment, openSegment_eq_Ioo' hn]
  exact ⟨coord h p, ⟨hlo, hhi⟩, place_coord hpa⟩

private lemma fixed_of_lt {h : Bool} {a b : Point}
    (haxis : a.1 = b.1 ∨ a.2 = b.2) (hvar : low h a b < high h a b) :
    coord (!h) a = coord (!h) b := by
  have hn : coord h a ≠ coord h b := by
    intro heq
    simp [heq] at hvar
  cases h with
  | false =>
      change a.2 ≠ b.2 at hn
      exact haxis.resolve_right hn
  | true =>
      change a.1 ≠ b.1 at hn
      exact haxis.resolve_left hn

private lemma fixed_point {h : Bool} {a b p : Point} (hp : p ∈ segment ℝ a b)
    (hfix : coord (!h) a = coord (!h) b) :
    coord (!h) p = coord (!h) a := by
  have hm := coord_mem hp (!h)
  have h₁ : coord (!h) a ≤ coord (!h) p := by simpa [hfix] using hm.1
  have h₂ : coord (!h) p ≤ coord (!h) a := by simpa [hfix] using hm.2
  exact le_antisymm h₂ h₁

private lemma common_point {n : ℕ} (hn : 0 < n) {a b : Fin n → Point}
    (haxis : ∀ i, (a i).1 = (b i).1 ∨ (a i).2 = (b i).2)
    (hpair : ∀ i j, i ≠ j → (segment ℝ (a i) (b i) ∩ segment ℝ (a j) (b j)).Nonempty) :
    ∃ p, ∀ i, p ∈ segment ℝ (a i) (b i) := by
  let m (h : Bool) := Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (fun i : Fin n ↦ low h (a i) (b i))
  have hm (h : Bool) (j : Fin n) : m h ∈ Icc (low h (a j) (b j)) (high h (a j) (b j)) := by
    refine ⟨Finset.le_sup' (s := Finset.univ) (fun i ↦ low h (a i) (b i))
      (Finset.mem_univ j), ?_⟩
    apply Finset.sup'_le
    intro i _
    by_cases hne : i = j
    · subst i
      exact min_le_max
    · obtain ⟨p, hpi, hpj⟩ := hpair i j hne
      exact (coord_mem hpi h).1.trans (coord_mem hpj h).2
  refine ⟨(m true, m false), fun i ↦ segment_mem_of_coords (haxis i) (fun h ↦ ?_)⟩
  cases h
  · exact hm false i
  · exact hm true i

private lemma common_unique {n : ℕ} (hn : 1 < n) {a b : Fin n → Point}
    (haxis : ∀ i, (a i).1 = (b i).1 ∨ (a i).2 = (b i).2)
    (hdis : ∀ i j, i ≠ j → Disjoint (openSegment ℝ (a i) (b i)) (openSegment ℝ (a j) (b j)))
    {p q : Point} (hp : ∀ i, p ∈ segment ℝ (a i) (b i))
    (hq : ∀ i, q ∈ segment ℝ (a i) (b i)) : p = q := by
  by_contra hne
  obtain ⟨h, hdiff⟩ : ∃ h : Bool, coord h p ≠ coord h q := by
    by_cases hx : p.1 = q.1
    · exact ⟨false, fun hy ↦ hne (Prod.ext hx hy)⟩
    · exact ⟨true, hx⟩
  let r := place h (coord (!h) p) ((coord h p + coord h q) / 2)
  have hr (i : Fin n) : r ∈ openSegment ℝ (a i) (b i) := by
    have hpi := coord_mem (hp i) h
    have hqi := coord_mem (hq i) h
    have hl : low h (a i) (b i) < (coord h p + coord h q) / 2 := by
      rcases lt_or_gt_of_ne hdiff with hd | hd <;> linarith [hpi.1, hqi.1]
    have hh : (coord h p + coord h q) / 2 < high h (a i) (b i) := by
      rcases lt_or_gt_of_ne hdiff with hd | hd <;> linarith [hpi.2, hqi.2]
    have hf := fixed_of_lt (haxis i) (hl.trans hh)
    exact open_mem_of_coords hf
      (by unfold r; rw [other_place]; exact fixed_point (hp i) hf)
      (by simpa only [r, coord_place] using hl)
      (by simpa only [r, coord_place] using hh)
  have hi : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, hn⟩ := by
    intro h
    have hv : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  exact (Set.disjoint_left.mp (hdis _ _ hi)) (hr _) (hr _)

private abbrev Dir := Bool × Bool

private def available (a b p : Point) (d : Dir) : Prop :=
  if d.2 then coord d.1 p < high d.1 a b else low d.1 a b < coord d.1 p

private lemma directions {a b p : Point} (hne : a ≠ b) (hp : p ∈ segment ℝ a b) :
    ∃ d : Dir, available a b p d := by
  obtain ⟨h, hdiff⟩ : ∃ h : Bool, coord h a ≠ coord h b := by
    by_cases hx : a.1 = b.1
    · exact ⟨false, fun hy ↦ hne (Prod.ext hx hy)⟩
    · exact ⟨true, hx⟩
  have hm := coord_mem hp h
  have hlt : low h a b < high h a b := min_lt_max.mpr hdiff
  by_cases hh : coord h p < high h a b
  · exact ⟨(h, true), hh⟩
  · exact ⟨(h, false), hlt.trans_le (le_of_not_gt hh)⟩

private lemma exclusive {a b c e p : Point} {d : Dir}
    (ha : a.1 = b.1 ∨ a.2 = b.2) (hc : c.1 = e.1 ∨ c.2 = e.2)
    (hpa : p ∈ segment ℝ a b) (hpc : p ∈ segment ℝ c e)
    (hd : Disjoint (openSegment ℝ a b) (openSegment ℝ c e))
    (hda : available a b p d) (hdc : available c e p d) : False := by
  obtain ⟨h, sign⟩ := d
  have hap := coord_mem hpa h
  have hcp := coord_mem hpc h
  have ⟨w, hal, hah, hcl, hch⟩ :
      ∃ w : ℝ, low h a b < w ∧ w < high h a b ∧ low h c e < w ∧ w < high h c e := by
    cases sign
    · change low h a b < coord h p at hda
      change low h c e < coord h p at hdc
      have hg := max_lt hda hdc
      refine ⟨(max (low h a b) (low h c e) + coord h p) / 2, ?_, ?_, ?_, ?_⟩
      · linarith [le_max_left (low h a b) (low h c e)]
      · linarith [hap.2]
      · linarith [le_max_right (low h a b) (low h c e)]
      · linarith [hcp.2]
    · change coord h p < high h a b at hda
      change coord h p < high h c e at hdc
      have hg := lt_min hda hdc
      refine ⟨(coord h p + min (high h a b) (high h c e)) / 2, ?_, ?_, ?_, ?_⟩
      · linarith [hap.1]
      · linarith [min_le_left (high h a b) (high h c e)]
      · linarith [hcp.1]
      · linarith [min_le_right (high h a b) (high h c e)]
  let r := place h (coord (!h) p) w
  have hab := fixed_of_lt ha (hal.trans hah)
  have hce := fixed_of_lt hc (hcl.trans hch)
  have hd_mem : r ∈ openSegment ℝ a b → r ∉ openSegment ℝ c e := fun hr ↦ Set.disjoint_left.mp hd hr
  apply hd_mem
  · apply open_mem_of_coords hab
    · unfold r
      rw [other_place]
      exact fixed_point hpa hab
    · simpa only [r, coord_place] using hal
    · simpa only [r, coord_place] using hah
  · apply open_mem_of_coords hce
    · unfold r
      rw [other_place]
      exact fixed_point hpc hce
    · simpa only [r, coord_place] using hcl
    · simpa only [r, coord_place] using hch

private lemma four_endpoints {a b : Fin 4 → Point}
    (hne : ∀ i, a i ≠ b i)
    (haxis : ∀ i, (a i).1 = (b i).1 ∨ (a i).2 = (b i).2)
    (hdis : ∀ i j, i ≠ j → Disjoint (openSegment ℝ (a i) (b i)) (openSegment ℝ (a j) (b j)))
    {p : Point} (hp : ∀ i, p ∈ segment ℝ (a i) (b i)) :
    ∀ i, p = a i ∨ p = b i := by
  choose f hf using fun i ↦ directions (hne i) (hp i)
  have hf_unique {i j : Fin 4} {d : Dir}
      (hi : available (a i) (b i) p d) (hj : available (a j) (b j) p d) : i = j := by
    by_contra hij
    exact exclusive (haxis i) (haxis j) (hp i) (hp j) (hdis i j hij) hi hj
  have hinj : Function.Injective f := fun i j hij ↦ hf_unique (hij ▸ hf i) (hf j)
  have hs : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by decide⟩ |>.2
  have happ {i : Fin 4} {d : Dir} (h : available (a i) (b i) p d) : f i = d := by
    obtain ⟨j, rfl⟩ := hs d
    rw [hf_unique h (hf j)]
  intro i
  by_contra! hi
  have main (h : Bool) (hfix : coord (!h) (a i) = coord (!h) (b i)) : False := by
    have hc := fixed_point (hp i) hfix
    have hpa : coord h p ≠ coord h (a i) := by
      intro he
      apply hi.1
      rw [← place_coord hc, he, place_coord (c := coord (!h) (a i)) rfl]
    have hpb : coord h p ≠ coord h (b i) := by
      intro he
      apply hi.2
      rw [← place_coord (hc.trans hfix), he, place_coord (c := coord (!h) (b i)) rfl]
    have hm := coord_mem (hp i) h
    have hlo : low h (a i) (b i) < coord h p := lt_of_le_of_ne hm.1 (by
      rcases min_choice (coord h (a i)) (coord h (b i)) with ha | hb
      · simpa only [low, ha] using hpa.symm
      · simpa only [low, hb] using hpb.symm)
    have hhi : coord h p < high h (a i) (b i) := lt_of_le_of_ne hm.2 (by
      rcases max_choice (coord h (a i)) (coord h (b i)) with ha | hb
      · simpa only [high, ha] using hpa
      · simpa only [high, hb] using hpb)
    have hd₁ : f i = (h, false) := happ hlo
    have hd₂ : f i = (h, true) := happ hhi
    have := congrArg Prod.snd (hd₁.symm.trans hd₂)
    simp at this
  rcases haxis i with h | h
  · exact main false h
  · exact main true h

end OMA.X_arxiv_2610_05838

open OMA.X_arxiv_2610_05838 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_05838.main := by
  constructor
  · intro a b hne haxis hpair hdis
    obtain ⟨p, hp⟩ := common_point (by decide) haxis hpair
    exact ⟨p, hp, fun q hq ↦ common_unique (by decide) haxis hdis hq hp⟩
  · intro a b hne haxis hpair hdis
    obtain ⟨p, hp⟩ := common_point (by decide) haxis hpair
    exact ⟨p, fun i ↦ ⟨hp i, four_endpoints hne haxis hdis hp i⟩,
      fun q hq ↦ common_unique (by decide) haxis hdis hq hp⟩
