import OMAStatements.S_mo_488172
import Mathlib

namespace OMA.S_mo_488172

open CelticTransfer CelticColors

theorem pairingsAux_length {α : Type} [DecidableEq α] :
    ∀ (k : ℕ) (l : List α), l.length < 2 * k →
      (pairingsAux k l).length = matchingCount l.length := by
  intro k
  induction k with
  | zero => intro l h; omega
  | succ k ih =>
    intro l h
    cases l with
    | nil => simp [pairingsAux, matchingCount]
    | cons a xs =>
      simp only [pairingsAux, List.length_flatMap, List.length_map]
      have hx : ∀ b ∈ xs, (pairingsAux k (xs.erase b)).length = matchingCount (xs.length - 1) := by
        intro b hb
        have hl : (xs.erase b).length = xs.length - 1 := List.length_erase_of_mem hb
        have hp : 0 < xs.length := List.length_pos_of_mem hb
        rw [ih _ (by rw [hl]; simp only [List.length_cons] at h; omega), hl]
      rw [List.map_congr_left hx, List.map_const', List.sum_replicate]
      cases xs with
      | nil => simp [matchingCount]
      | cons y ys => simp [matchingCount]

theorem configurations_length {α : Type} [DecidableEq α] (ts : List (List α)) :
    (configurations ts).length = (ts.map (fun t => matchingCount t.length)).prod := by
  induction ts with
  | nil => simp [configurations]
  | cons t ts ih =>
    simp only [configurations, List.length_flatMap, List.length_map, List.map_cons,
      List.prod_cons]
    rw [List.map_const', List.sum_replicate, ih]
    have : (pairings t).length = matchingCount t.length :=
      pairingsAux_length _ _ (by omega)
    rw [this]
    simp

theorem transfer_coeff {α : Type} [DecidableEq α] (b : Finset α) (γ : α → α)
    (ts : List (List α)) :
    ∀ (w : α → α) (g : ℕ), (transfer b γ ts w).coeff g =
      ((configurations ts).filter (fun ps => score b γ w ps = g)).length := by
  induction ts with
  | nil =>
    intro w g
    simp only [transfer, configurations]
    rw [Polynomial.coeff_X_pow]
    by_cases h : g = boundaryCount b γ w
    · simp [score, h]
    · have h' : ¬ boundaryCount b γ w = g := fun e => h e.symm
      simp [score, h, h']
  | cons t ts ih =>
    intro w g
    simp only [transfer, configurations]
    rw [← List.countP_eq_length_filter, List.countP_flatMap, Polynomial.coeff_list_sum_map]
    congr 1
    apply List.map_congr_left
    intro p _
    simp only [Function.comp, List.countP_map]
    rw [Polynomial.coeff_X_pow_mul', ih, ← List.countP_eq_length_filter]
    split_ifs with hle
    · congr 1
      funext ps
      simp only [Function.comp, score]
      apply decide_eq_decide.mpr
      omega
    · symm
      rw [List.countP_eq_zero]
      intro ps _ hh
      have hh2 := of_decide_eq_true hh
      simp only [score] at hh2
      omega

theorem transfer_eval_one {α : Type} [DecidableEq α] (b : Finset α) (γ : α → α)
    (ts : List (List α)) :
    ∀ (w : α → α), (transfer b γ ts w).eval 1 = (configurations ts).length := by
  induction ts with
  | nil => intro w; simp [transfer, configurations]
  | cons t ts ih =>
    intro w
    simp only [transfer, configurations, List.length_flatMap, List.length_map]
    rw [Polynomial.eval_listSum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    simp [ih]

theorem tiles_prod (n : ℕ) :
    ((CelticSquare.tiles n).map (fun t => matchingCount t.length)).prod = 3 ^ (n * n) := by
  have h1 : (CelticSquare.tiles n).map (fun t => matchingCount t.length) =
      List.replicate (n * n) 3 := by
    rw [List.eq_replicate_iff]
    constructor
    · simp [CelticSquare.tiles, List.length_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_def]
    · intro x hx
      simp only [CelticSquare.tiles, List.mem_map, List.mem_flatten, List.mem_ofFn] at hx
      obtain ⟨t, ⟨l, ⟨r, rfl⟩, ht⟩, rfl⟩ := hx
      rw [List.mem_ofFn] at ht
      obtain ⟨c, rfl⟩ := ht
      simp [CelticSquare.tile, matchingCount]
  rw [h1, List.prod_replicate]

theorem chi_respects {V E Q : Type} {P : V → Type} (edge : (v : V) → P v → E)
    (s : Routing P) (χ : E → Q) (h : ∀ v, localOK edge χ v (s v)) {a b : E}
    (hab : Relation.EqvGen (adjacent edge s) a b) : χ a = χ b := by
  induction hab with
  | rel x y hxy =>
    obtain ⟨v, i, rfl, rfl⟩ := hxy
    exact h v i
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

theorem card_step {V E B Q : Type} {P : V → Type} (edge : (v : V) → P v → E) (bd : B → E)
    (c : B → Q) (s : Routing P) :
    Nat.card {χ : FixedColor bd c // ∀ v, localOK edge χ.val v (s v)} =
      Nat.card (Extension (component edge s ∘ bd) c) := by
  apply Nat.card_congr
  refine ⟨fun χ => ⟨Quotient.lift χ.val.val (fun a b hab => chi_respects edge s χ.val.val χ.property hab),
      fun b => χ.val.property b⟩,
    fun h => ⟨⟨fun e => h.val (component edge s e), fun b => h.property b⟩,
      fun v i => congrArg h.val (Quotient.sound (Relation.EqvGen.rel _ _ ⟨v, i, rfl, rfl⟩))⟩,
    ?_, ?_⟩
  · intro χ
    rfl
  · intro h
    apply Subtype.ext
    funext z
    induction z using Quotient.inductionOn with
    | _ a => rfl

theorem extension_card_pos {B C Q : Type} [Finite C] (f : B → C) (c : B → Q)
    (h : agrees f c) :
    Nat.card (Extension f c) = Nat.card Q ^ Nat.card {z : C // z ∉ Set.range f} := by
  classical
  rw [← Nat.card_fun]
  apply Nat.card_congr
  refine ⟨fun e z => e.val z.val,
    fun g => ⟨fun z => if hz : ∃ b, f b = z then c hz.choose else g ⟨z, hz⟩, ?_⟩, ?_, ?_⟩
  · intro b
    have hb : ∃ b', f b' = f b := ⟨b, rfl⟩
    simp only [dif_pos hb]
    exact h _ _ hb.choose_spec
  · intro e
    apply Subtype.ext
    funext z
    by_cases hz : ∃ b, f b = z
    · simp only [dif_pos hz]
      rw [← e.property hz.choose, hz.choose_spec]
    · simp only [dif_neg hz]
  · intro g
    funext z
    have hz : ¬ ∃ b, f b = z.val := z.property
    simp only [dif_neg hz]

theorem extension_card_neg {B C Q : Type} (f : B → C) (c : B → Q)
    (h : ¬ agrees f c) : Nat.card (Extension f c) = 0 := by
  rw [Nat.card_eq_zero]
  left
  constructor
  intro e
  apply h
  intro i j hij
  rw [← e.property i, ← e.property j, hij]

end OMA.S_mo_488172

open OMA.S_mo_488172 OMA.S_mo_488172.CelticTransfer OMA.S_mo_488172.CelticColors

theorem OMA.solution : type_of% @OMA.S_mo_488172.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n g
    unfold CelticSquare.distribution
    rw [transfer_coeff, configurations_length, tiles_prod]
    push_cast
    rfl
  · intro n
    unfold CelticSquare.distribution
    rw [transfer_eval_one, configurations_length, tiles_prod]
  · intro α _ b γ w ts g
    exact ⟨transfer_coeff b γ ts w g, configurations_length ts⟩
  · intro V E B Q P _ _ _ _ edge bd c
    classical
    have key : ∀ s : Routing P,
        (if agrees (component edge s ∘ bd) c then (Nat.card Q) ^ closedCount edge bd s else 0) =
          Nat.card {χ : FixedColor bd c // ∀ v, localOK edge χ.val v (s v)} := by
      intro s
      rw [card_step edge bd c s]
      by_cases h : agrees (component edge s ∘ bd) c
      · rw [if_pos h, extension_card_pos _ _ h]
        rfl
      · rw [if_neg h, extension_card_neg _ _ h]
    have lhs : ∀ χ : FixedColor bd c, ∏ v, Nat.card (LocalMatch edge χ.val v) =
        Nat.card {s : Routing P // ∀ v, localOK edge χ.val v (s v)} := by
      intro χ
      rw [← Nat.card_pi]
      exact Nat.card_congr ⟨fun f => ⟨fun v => (f v).val, fun v => (f v).property⟩,
        fun s v => ⟨s.val v, s.property v⟩, fun _ => rfl, fun _ => rfl⟩
    rw [Finset.sum_congr rfl (fun χ _ => lhs χ), Finset.sum_congr rfl (fun s _ => key s),
      ← Nat.card_sigma, ← Nat.card_sigma]
    exact Nat.card_congr ⟨fun x => ⟨x.2.val, ⟨x.1, x.2.property⟩⟩,
      fun y => ⟨y.2.val, ⟨y.1, y.2.property⟩⟩, fun _ => rfl, fun _ => rfl⟩
