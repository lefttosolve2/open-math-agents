import OMAStatements.S_mo_504530
import Mathlib

private abbrev Row := Fin 27 ↪ Fin 52
private abbrev View := Fin 27 × (Fin 26 → Fin 52)
private def see (a : Row) (i : Fin 27) : View := (i, fun j => a (i.succAbove j))
private noncomputable def opts (a : Row) : Finset View := Finset.univ.image (see a)
private lemma reconstruct {a b : Row} {i : Fin 27} (h : see a i = see b i) (e : a i = b i) : a = b := by
  apply Function.Embedding.ext
  intro k
  by_cases hk : k = i
  · simpa [hk] using e
  · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hk
    rw [← hj]
    exact congrFun (congrArg Prod.snd h) j
private def obs (p : Row × Fin 27) := see p.1 p.2
private lemma hall (s : Finset Row) : s.card ≤ (s.biUnion opts).card := by
  classical
  let d := s ×ˢ (Finset.univ : Finset (Fin 27))
  have hh := Finset.card_le_mul_card_image_of_maps_to (f := obs) (s := d) (t := s.biUnion opts) (by
    rintro ⟨a,i⟩ hp
    exact Finset.mem_biUnion.mpr ⟨a, (Finset.mem_product.mp hp).1, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩) 27
  have bound : d.card ≤ 27 * (s.biUnion opts).card := by
    apply hh
    intro v hv
    obtain ⟨a, ha, hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    let t := (Finset.univ.image (fun j : Fin 26 => a (i.succAbove j)))ᶜ
    have hc : t.card = 26 := by
      have inj : Function.Injective (fun j : Fin 26 => a (i.succAbove j)) := a.injective.comp i.succAbove_right_injective
      rw [show t.card = _ from Finset.card_compl _, Finset.card_image_of_injective _ inj]
      simp
    have hle := Finset.card_le_card_of_injOn (s := d.filter (fun p => obs p = see a i)) (t := t) (fun p => p.1 p.2) (by
      rintro ⟨b,k⟩ hp
      have e := (Finset.mem_filter.mp hp).2
      have ek : k = i := congrArg Prod.fst e
      subst k
      apply Finset.mem_compl.mpr
      intro hz
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hz
      have ej : b (i.succAbove j) = a (i.succAbove j) := congrFun (congrArg Prod.snd e) j
      exact i.succAbove_ne j (b.injective (ej.trans hj))) (by
      rintro ⟨b,k⟩ hb ⟨c,l⟩ hc' he
      have eb := (Finset.mem_filter.mp hb).2
      have ec := (Finset.mem_filter.mp hc').2
      have ek : k = i := congrArg Prod.fst eb
      have el : l = i := congrArg Prod.fst ec
      subst k
      subst l
      have hbc : b = c := reconstruct (i := i) (eb.trans ec.symm) he
      rw [hbc])
    omega
  simp [d] at bound
  omega

theorem OMA.solution : type_of% @OMA.S_mo_504530.main := by
  classical
  obtain ⟨f, hf, hm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective opts).mp hall
  have hx : ∀ a, ∃ i, see a i = f a := fun a => by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hm a)
    exact ⟨i, hi⟩
  choose g hg using hx
  refine ⟨g, fun i v => if h : ∃ a, f a = (i,v) then h.choose i else 0, ?_⟩
  intro a
  have he := (hg a).symm
  have hex : ∃ b, f b = see a (g a) := ⟨a, he⟩
  change (if h : ∃ b, f b = see a (g a) then h.choose (g a) else 0) = _
  rw [dif_pos hex, hf (hex.choose_spec.trans he.symm)]
