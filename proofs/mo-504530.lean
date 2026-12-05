import OMAStatements.S_mo_504530
import Mathlib

namespace Mo504530

abbrev Deal := Fin 27 ↪ Fin 52
abbrev Msg := Fin 27 × (Fin 26 → Fin 52)

def msg (a : Deal) (i : Fin 27) : Msg := (i, fun j => a (i.succAbove j))

theorem msg_inj (a : Deal) : Function.Injective (msg a) := fun _ _ h => congrArg Prod.fst h

def t (a : Deal) : Finset Msg := Finset.univ.image (msg a)

theorem card_t (a : Deal) : (t a).card = 27 := by
  rw [t, Finset.card_image_of_injective _ (msg_inj a)]
  simp

theorem mem_t (a : Deal) (i : Fin 27) (w : Fin 26 → Fin 52) (h : (i, w) ∈ t a) :
    msg a i = (i, w) := by
  obtain ⟨i', _, hi'⟩ := Finset.mem_image.mp h
  have h2 : i' = i := congrArg Prod.fst hi'
  rw [h2] at hi'
  exact hi'

theorem deal_ext (a a' : Deal) (i : Fin 27) (h1 : msg a i = msg a' i) (h2 : a i = a' i) :
    a = a' := by
  apply DFunLike.ext
  intro k
  rcases Fin.eq_self_or_eq_succAbove i k with h | ⟨j, h⟩
  · rw [h]
    exact h2
  · rw [h]
    exact congrFun (congrArg Prod.snd h1) j

theorem hall (s : Finset Deal) : s.card ≤ (s.biUnion t).card := by
  classical
  have key := Finset.card_mul_le_card_mul (fun (a : Deal) (b : Msg) => b ∈ t a)
    (s := s) (t := s.biUnion t) (m := 27) (n := 26) ?_ ?_
  · omega
  · intro a ha
    have h1 : (s.biUnion t).bipartiteAbove (fun (a : Deal) (b : Msg) => b ∈ t a) a = t a := by
      ext b
      simp only [Finset.bipartiteAbove, Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨⟨a, ha, h⟩, h⟩
    rw [h1, card_t]
  · rintro ⟨i, w⟩ _
    rcases (s.bipartiteBelow (fun (a : Deal) (b : Msg) => b ∈ t a) (i, w)).eq_empty_or_nonempty
      with he | ⟨a₀, ha₀⟩
    · rw [he]
      simp
    · have hmem : ∀ a ∈ s.bipartiteBelow (fun (a : Deal) (b : Msg) => b ∈ t a) (i, w),
          msg a i = (i, w) := by
        intro a ha
        simp only [Finset.bipartiteBelow, Finset.mem_filter] at ha
        exact mem_t a i w ha.2
      have hw : w = fun j => a₀ (i.succAbove j) := (congrArg Prod.snd (hmem a₀ ha₀)).symm
      have hwinj : Function.Injective w := by
        rw [hw]
        intro j j' hjj
        exact Fin.succAbove_right_injective (a₀.injective hjj)
      have hcard : ((Finset.univ.image w)ᶜ).card = 26 := by
        rw [Finset.card_compl, Finset.card_image_of_injective _ hwinj]
        simp
      refine le_trans (Finset.card_le_card_of_injOn (t := (Finset.univ.image w)ᶜ)
        (fun a => a i) ?_ ?_) hcard.le
      · intro a ha
        simp only [Finset.coe_compl, Finset.coe_image, Finset.coe_univ, Set.image_univ,
          Set.mem_compl_iff, Set.mem_range, not_exists]
        intro j hj
        have h1 : a (i.succAbove j) = w j := congrFun (congrArg Prod.snd (hmem a ha)) j
        have h2 : a (i.succAbove j) = a i := h1.trans hj
        exact Fin.succAbove_ne i j (a.injective h2)
      · intro a ha a' ha' h
        exact deal_ext a a' i ((hmem a ha).trans (hmem a' ha').symm) h

theorem main' : ∃ (assistant : (Fin 27 ↪ Fin 52) → Fin 27)
    (magician : Fin 27 → (Fin 26 → Fin 52) → Fin 52),
    ∀ a : Fin 27 ↪ Fin 52,
      magician (assistant a) (fun j => a ((assistant a).succAbove j)) = a (assistant a) := by
  classical
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  have hf : ∀ a : Deal, f a = msg a (f a).1 := by
    intro a
    have h1 : ((f a).1, (f a).2) ∈ t a := hft a
    exact (mem_t a (f a).1 (f a).2 h1).symm
  refine ⟨fun a => (f a).1,
    fun i w => if h : ∃ a : Deal, f a = (i, w) then h.choose i else 0, ?_⟩
  intro a
  have hex : ∃ a' : Deal, f a' = ((f a).1, fun j => a ((f a).1.succAbove j)) := ⟨a, hf a⟩
  show (if h : ∃ a' : Deal, f a' = ((f a).1, fun j => a ((f a).1.succAbove j))
    then h.choose (f a).1 else 0) = a (f a).1
  rw [dif_pos hex]
  have h2 : hex.choose = a := hfinj (hex.choose_spec.trans (hf a).symm)
  rw [h2]

end Mo504530

theorem OMA.solution : type_of% @OMA.S_mo_504530.main := Mo504530.main'
