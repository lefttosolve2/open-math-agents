import OMAStatements.S_mo_488172
import Mathlib

/-!
# Distribution of the rope count in a random Celtic tiling

Source: https://mathoverflow.net/questions/488172
Credit: @strickvl

The source calls its component count the genus. We follow the polygon convention
given there. Join exposed terminals in cyclic boundary order; if the internal
routing has L closed components and joins the boundary by a matching β, its
score is L plus the number of cycles of the boundary successor composed with β.
Each even-sided tile independently chooses a uniform matching. The square
specialization includes the exposed boundary ports of the pictured grid.
-/


namespace OMA.X_mo_488172
open OMA.S_mo_488172 OMA.S_mo_488172.CelticTransfer Polynomial

lemma pairingsAux_length {α : Type*} [DecidableEq α] :
    ∀ (k : ℕ) (l : List α), l.length < k →
      (pairingsAux k l).length = matchingCount l.length := by
  intro k
  induction k with
  | zero => intro l h; omega
  | succ k ih =>
    intro l hl
    cases l with
    | nil => simp [pairingsAux, matchingCount]
    | cons a xs =>
      simp only [pairingsAux, List.length_flatMap, List.length_map, List.length_cons]
      have hc : ∀ b ∈ xs, (pairingsAux k (xs.erase b)).length = matchingCount (xs.length - 1) := by
        intro b hb
        rw [ih _ (by rw [List.length_erase_of_mem hb]; simp at hl; omega),
          List.length_erase_of_mem hb]
      rw [List.map_congr_left hc, List.map_const', List.sum_replicate, smul_eq_mul]
      rcases xs with _ | ⟨x, ys⟩
      · simp [matchingCount]
      · simp [matchingCount]

lemma pairings_length {α : Type*} [DecidableEq α] (l : List α) :
    (pairings l).length = matchingCount l.length :=
  pairingsAux_length _ l (Nat.lt_succ_self _)

lemma configurations_length {α : Type*} [DecidableEq α] (ts : List (List α)) :
    (configurations ts).length = (ts.map (fun t => matchingCount t.length)).prod := by
  induction ts with
  | nil => simp [configurations]
  | cons t ts ih =>
    simp only [configurations, List.length_flatMap, List.length_map, List.map_cons, List.prod_cons]
    rw [List.map_const', List.sum_replicate, smul_eq_mul, pairings_length, ih]

lemma transfer_coeff {α : Type*} [DecidableEq α] (b : Finset α) (γ : α → α) :
    ∀ (ts : List (List α)) (w : α → α) (g : ℕ),
      (transfer b γ ts w).coeff g =
        ((configurations ts).filter (fun ps => score b γ w ps = g)).length := by
  intro ts
  induction ts with
  | nil =>
    intro w g
    simp only [transfer, configurations, Polynomial.coeff_X_pow]
    by_cases h : boundaryCount b γ w = g
    · subst h; simp [score, List.filter_cons]
    · rw [if_neg (Ne.symm h)]; simp [score, List.filter_cons, h]
  | cons t ts ih =>
    intro w g
    simp only [transfer, configurations]
    rw [← Polynomial.lcoeff_apply, map_list_sum, List.map_map, List.filter_flatMap,
      List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply, Polynomial.lcoeff_apply, Polynomial.coeff_X_pow_mul',
      List.filter_map, List.length_map, score]
    split_ifs with hle
    · rw [ih]
      congr 1
      apply List.filter_congr
      intro ps _
      have hs : score b γ w (p :: ps) = (install w p).1 + score b γ (install w p).2 ps := rfl
      simp only [decide_eq_decide, Function.comp_apply, hs]
      omega
    · symm
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro ps _
      have hs : score b γ w (p :: ps) = (install w p).1 + score b γ (install w p).2 ps := rfl
      simp only [Function.comp_apply, decide_eq_true_eq, hs]
      omega

lemma transfer_eval {α : Type*} [DecidableEq α] (b : Finset α) (γ : α → α) :
    ∀ (ts : List (List α)) (w : α → α),
      (transfer b γ ts w).eval 1 = (configurations ts).length := by
  intro ts
  induction ts with
  | nil => intro w; simp [transfer, configurations]
  | cons t ts ih =>
    intro w
    simp only [transfer, configurations]
    rw [← Polynomial.coe_evalRingHom, map_list_sum, List.map_map, List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro p _
    simp [ih]


section colors
open OMA.S_mo_488172.CelticColors
open scoped Classical

variable {V E B Q : Type} {P : V → Type}

lemma ok_iff (edge : (v : V) → P v → E) (s : Routing P) (χ : E → Q) :
    (∀ v, localOK edge χ v (s v)) ↔
      ∀ e₁ e₂, component edge s e₁ = component edge s e₂ → χ e₁ = χ e₂ := by
  constructor
  · intro h
    have key : ∀ a b, Relation.EqvGen (adjacent edge s) a b → χ a = χ b := by
      intro a b hr
      induction hr with
      | rel a b hab =>
        obtain ⟨v, i, rfl, rfl⟩ := hab
        exact h v i
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    intro e₁ e₂ he
    exact key _ _ (Quotient.exact he)
  · intro h v i
    apply h
    exact Quot.sound (Relation.EqvGen.rel _ _ ⟨v, i, rfl, rfl⟩)

lemma card_sub {α : Type} [Fintype α] (p : α → Prop) :
    Nat.card {x // p x} = ∑ x, if p x then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

lemma fiber_empty (edge : (v : V) → P v → E) (bd : B → E) (c : B → Q) (s : Routing P)
    (hn : ¬ agrees (component edge s ∘ bd) c) :
    IsEmpty {χ : FixedColor bd c // ∀ v, localOK edge χ.val v (s v)} := by
  refine ⟨fun ⟨χ, hχ⟩ => hn ?_⟩
  intro i j hij
  rw [← χ.2 i, ← χ.2 j]
  exact (ok_iff edge s χ.val).1 hχ _ _ hij

noncomputable def fiberEquiv (edge : (v : V) → P v → E) (bd : B → E) (c : B → Q) (s : Routing P)
    (ha : agrees (component edge s ∘ bd) c) :
    {χ : FixedColor bd c // ∀ v, localOK edge χ.val v (s v)} ≃
      ({z : Component edge s // z ∉ Set.range (component edge s ∘ bd)} → Q) where
  toFun χ := fun z => χ.1.1 (Quotient.out z.1)
  invFun f :=
    let G : Component edge s → Q := fun z =>
      if hz : z ∈ Set.range (component edge s ∘ bd) then c hz.choose else f ⟨z, hz⟩
    ⟨⟨fun e => G (component edge s e), by
      intro b
      have hz : component edge s (bd b) ∈ Set.range (component edge s ∘ bd) := ⟨b, rfl⟩
      simp only [G, dif_pos hz]
      exact ha _ _ hz.choose_spec⟩, by
      rw [ok_iff]
      intro e₁ e₂ he
      simp only [he]⟩
  left_inv χ := by
    have hf := (ok_iff edge s χ.1.1).1 χ.2
    apply Subtype.ext; apply Subtype.ext
    funext e
    by_cases hz : component edge s e ∈ Set.range (component edge s ∘ bd)
    · simp only [dif_pos hz]
      rw [← χ.1.2 hz.choose]
      exact hf _ _ hz.choose_spec
    · simp only [dif_neg hz]
      exact hf _ _ (Quotient.out_eq _)
  right_inv f := by
    funext z
    have h1 : component edge s (Quotient.out z.1) = z.1 := Quotient.out_eq _
    simp only [h1, dif_neg z.2]

lemma fiber_card [Finite E] (edge : (v : V) → P v → E) (bd : B → E) (c : B → Q) (s : Routing P) :
    Nat.card {χ : FixedColor bd c // ∀ v, localOK edge χ.val v (s v)} =
      if agrees (component edge s ∘ bd) c then (Nat.card Q)^closedCount edge bd s else 0 := by
  split_ifs with ha
  · rw [Nat.card_congr (fiberEquiv edge bd c s ha), Nat.card_fun]
    rfl
  · haveI := fiber_empty edge bd c s ha
    exact Nat.card_of_isEmpty

lemma part4 [Fintype V] [∀ v, Fintype (P v)] [Fintype E] [Fintype Q]
    (edge : (v : V) → P v → E) (bd : B → E) (c : B → Q) :
    (∑ χ : FixedColor bd c, ∏ v, Nat.card (LocalMatch edge χ.val v)) =
      ∑ s : Routing P, if agrees (component edge s ∘ bd) c then
        (Nat.card Q)^closedCount edge bd s else 0 := by
  have hA : ∀ χ : FixedColor bd c, ∏ v, Nat.card (LocalMatch edge χ.val v) =
      ∑ s : Routing P, if (∀ v, localOK edge χ.val v (s v)) then 1 else 0 := by
    intro χ
    calc _ = Nat.card {s : Routing P // ∀ v, localOK edge χ.val v (s v)} := by
          rw [Nat.card_congr (Equiv.subtypePiEquivPi), Nat.card_pi]
      _ = _ := by convert card_sub _
  simp only [hA]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [← fiber_card]
  convert (card_sub _).symm

end colors

section sq
open OMA.S_mo_488172.CelticSquare OMA.S_mo_488172.CelticColors

lemma tiles_total (n : ℕ) :
    (configurations (tiles n)).length = 3^(n*n) := by
  rw [configurations_length]
  have h1 : (tiles n).map (fun t => matchingCount t.length) = List.replicate (n*n) 3 := by
    rw [List.eq_replicate_iff]
    constructor
    · simp [tiles, List.length_flatten, Function.comp_def, List.sum_ofFn]
    · intro b hb
      simp only [List.mem_map, tiles, List.mem_flatten, List.mem_ofFn] at hb
      obtain ⟨t, ⟨l, ⟨r, rfl⟩, ht⟩, rfl⟩ := hb
      simp only [List.mem_ofFn] at ht
      obtain ⟨c, rfl⟩ := ht
      rfl
  rw [h1, List.prod_replicate]

lemma part2 (n : ℕ) : (distribution n).eval 1 = 3^(n*n) := by
  rw [distribution, transfer_eval, tiles_total]

lemma part1 (n g : ℕ) :
    (((configurations (tiles n)).filter (fun ps =>
        score (boundary n) outer initial ps = g)).length : ℚ) /
        (configurations (tiles n)).length =
      ((distribution n).coeff g : ℚ) / 3^(n*n) := by
  rw [distribution, transfer_coeff, tiles_total]
  push_cast
  rfl

end sq

theorem sol : type_of% @OMA.S_mo_488172.main := by
  refine ⟨part1, part2, ?_, ?_⟩
  · intro α _ b γ w ts g
    exact ⟨transfer_coeff b γ ts w g, configurations_length ts⟩
  · intro V E B Q P _ _ _ _ edge bd c
    exact part4 edge bd c

end OMA.X_mo_488172

theorem OMA.solution : type_of% @OMA.S_mo_488172.main := OMA.X_mo_488172.sol
