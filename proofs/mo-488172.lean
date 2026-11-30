import OMAStatements.S_mo_488172
import Mathlib

/-!
MathOverflow question 488172 (https://mathoverflow.net/questions/488172): the distribution of the
rope count of a random Celtic tiling, through a transfer polynomial.

Proof outline:

* `pairingsAux_length`: the list of pairings of `m` ports has `matchingCount m` entries
  (induction on the fuel).
* `transfer_coeff`, `configurations_length`, `transfer_eval_one`: induction on the list of tiles,
  unfolding `transfer` and `configurations` in lockstep.
* `tiles_prod`: the square grid has `n * n` tiles with three matchings each.
* `graph_part`: double counting pairs (colouring, routing) that are locally compatible. For a
  fixed routing, compatible colourings are exactly the functions on components (`colorEquiv`),
  and extensions of the boundary colouring are counted by `ext_card`.

AI-assisted (Claude). Credit @timlantin.
-/

namespace OMA.P488172

open OMA.S_mo_488172 OMA.S_mo_488172.CelticTransfer OMA.S_mo_488172.CelticColors
open Polynomial

section Transfer

variable {α : Type} [DecidableEq α]

theorem pairingsAux_length : ∀ (k : ℕ) (l : List α), l.length < k →
    (pairingsAux k l).length = matchingCount l.length
  | 0, l, h => by omega
  | k+1, [], _ => by simp [pairingsAux, matchingCount]
  | k+1, a::xs, h => by
    have hk : xs.length < k := by simpa using h
    simp only [pairingsAux, List.length_flatMap, List.length_map]
    have h2 : ∀ b ∈ xs, (pairingsAux k (xs.erase b)).length = matchingCount (xs.length - 1) := by
      intro b hb
      rw [pairingsAux_length k (xs.erase b) (by rw [List.length_erase_of_mem hb]; omega),
        List.length_erase_of_mem hb]
    rw [List.map_congr_left h2]
    cases xs with
    | nil => simp [matchingCount]
    | cons b ys =>
      simp [matchingCount]
      ring

theorem pairings_length (t : List α) : (pairings t).length = matchingCount t.length :=
  pairingsAux_length _ _ (Nat.lt_succ_self _)

theorem filter_shift {β : Type} (l : List β) (f : β → ℕ) (r g : ℕ) :
    (l.filter (fun ps => decide (r + f ps = g))).length =
      if r ≤ g then (l.filter (fun ps => decide (f ps = g - r))).length else 0 := by
  split_ifs with h
  · congr 1
    apply List.filter_congr
    intro x _
    simp only [decide_eq_decide]
    omega
  · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro x _
    simp only [decide_eq_true_eq]
    omega

theorem transfer_coeff (b : Finset α) (γ : α → α) : ∀ (ts : List (List α)) (w : α → α) (g : ℕ),
    (transfer b γ ts w).coeff g =
      ((configurations ts).filter (fun ps => decide (score b γ w ps = g))).length
  | [], w, g => by
    simp only [transfer, configurations, score, coeff_X_pow, List.filter_cons, List.filter_nil]
    by_cases h : g = boundaryCount b γ w
    · simp [h]
    · have h' : ¬ boundaryCount b γ w = g := fun e => h e.symm
      simp [h, h']
  | t::ts, w, g => by
    have key : ∀ L : List (List (α × α)),
        ((L.map fun p => X^(install w p).1 * transfer b γ ts (install w p).2).sum).coeff g =
        ((L.flatMap (fun p => (configurations ts).map (p :: ·))).filter
          (fun ps => decide (score b γ w ps = g))).length := by
      intro L
      induction L with
      | nil => simp
      | cons p L ih =>
        rw [List.map_cons, List.sum_cons, coeff_add, ih, List.flatMap_cons, List.filter_append,
          List.length_append, List.filter_map, List.length_map, coeff_X_pow_mul']
        congr 1
        have := filter_shift (configurations ts) (score b γ (install w p).2) (install w p).1 g
        refine Eq.trans ?_ this.symm
        split_ifs with h
        · exact transfer_coeff b γ ts _ _
        · rfl
    exact key (pairings t)

theorem configurations_length : ∀ (ts : List (List α)),
    (configurations ts).length = (ts.map (fun t => matchingCount t.length)).prod
  | [] => by simp [configurations]
  | t::ts => by
    simp [configurations, List.length_flatMap, configurations_length ts, pairings_length]

theorem transfer_eval_one (b : Finset α) (γ : α → α) : ∀ (ts : List (List α)) (w : α → α),
    (transfer b γ ts w).eval 1 = (configurations ts).length
  | [], w => by simp [transfer, configurations]
  | t::ts, w => by
    have key : ∀ L : List (List (α × α)),
        ((L.map fun p => X^(install w p).1 * transfer b γ ts (install w p).2).sum).eval 1 =
        L.length * (configurations ts).length := by
      intro L
      induction L with
      | nil => simp
      | cons p L ih =>
        rw [List.map_cons, List.sum_cons, eval_add, ih, eval_mul, eval_pow, eval_X,
          transfer_eval_one b γ ts, List.length_cons]
        ring
    have h := key (pairings t)
    simp only [transfer]
    rw [h]
    simp [configurations, List.length_flatMap]

end Transfer

theorem tiles_prod (n : ℕ) :
    ((CelticSquare.tiles n).map (fun t => matchingCount t.length)).prod = 3^(n*n) := by
  rw [List.prod_eq_pow_card _ 3]
  · congr 1
    simp [CelticSquare.tiles, List.length_flatten, List.map_ofFn, Function.comp_def]
  · intro x hx
    simp only [CelticSquare.tiles, List.mem_map, List.mem_flatten, List.mem_ofFn] at hx
    obtain ⟨t, ⟨l, ⟨r, rfl⟩, ht⟩, rfl⟩ := hx
    simp only [List.mem_ofFn] at ht
    obtain ⟨c, rfl⟩ := ht
    simp [CelticSquare.tile, matchingCount]

section Colors

open scoped Classical

variable {V E B Q : Type} {P : V → Type}

theorem card_sub {T : Type} [Fintype T] (p : T → Prop) [DecidablePred p] :
    Nat.card {x // p x} = ∑ x : T, if p x then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

theorem ext_card {C : Type} [Finite C] [Finite Q] (f : B → C) (c : B → Q) :
    Nat.card (Extension f c) =
      if agrees f c then Nat.card Q ^ Nat.card {z : C // z ∉ Set.range f} else 0 := by
  split_ifs with h
  · rw [← Nat.card_fun]
    apply Nat.card_congr
    refine
      { toFun := fun e z => e.val z.val
        invFun := fun g => ⟨fun z => if hz : z ∈ Set.range f then c hz.choose else g ⟨z, hz⟩, ?_⟩
        left_inv := ?_
        right_inv := ?_ }
    · intro b
      have hz : f b ∈ Set.range f := ⟨b, rfl⟩
      exact (dif_pos hz).trans (h _ _ hz.choose_spec)
    · intro e
      apply Subtype.ext
      funext z
      by_cases hz : z ∈ Set.range f
      · exact (dif_pos hz).trans
          ((e.property hz.choose).symm.trans (congrArg e.val hz.choose_spec))
      · exact dif_neg hz
    · intro g
      funext z
      exact dif_neg z.property
  · rw [Nat.card_eq_zero]
    left
    constructor
    intro e
    apply h
    intro i j hij
    rw [← e.property i, ← e.property j, hij]

theorem lift_ok (edge : (v : V) → P v → E) (s : Routing P) (χ : E → Q)
    (h : ∀ v, localOK edge χ v (s v)) :
    ∀ a b, Relation.EqvGen (adjacent edge s) a b → χ a = χ b := by
  intro a b hab
  induction hab with
  | rel x y hxy =>
    obtain ⟨v, i, rfl, rfl⟩ := hxy
    exact h v i
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

def colorEquiv (edge : (v : V) → P v → E) (bd : B → E) (c : B → Q) (s : Routing P) :
    {χ : FixedColor bd c // ∀ v, localOK edge χ.val v (s v)} ≃
      Extension (component edge s ∘ bd) c where
  toFun χ := ⟨Quotient.lift χ.val.val
    (fun a b hab => lift_ok edge s χ.val.val χ.property a b hab), fun b => χ.val.property b⟩
  invFun h := ⟨⟨fun e => h.val (component edge s e), fun b => h.property b⟩,
    fun v i => congrArg h.val (Quotient.sound (Relation.EqvGen.rel _ _ ⟨v, i, rfl, rfl⟩))⟩
  left_inv χ := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv h := by
    apply Subtype.ext
    funext z
    induction z using Quotient.inductionOn
    rfl

theorem graph_part [Fintype V] [∀ v, Fintype (P v)] [Fintype E] [Fintype Q]
    (edge : (v : V) → P v → E) (bd : B → E) (c : B → Q) :
    (∑ χ : FixedColor bd c, ∏ v, Nat.card (LocalMatch edge χ.val v)) =
      ∑ s : Routing P, if agrees (component edge s ∘ bd) c then
        (Nat.card Q)^closedCount edge bd s else 0 := by
  have h1 : ∀ χ : FixedColor bd c, ∏ v, Nat.card (LocalMatch edge χ.val v) =
      ∑ s : Routing P, if (∀ v, localOK edge χ.val v (s v)) then 1 else 0 := by
    intro χ
    calc ∏ v, Nat.card (LocalMatch edge χ.val v)
        = Nat.card ((v : V) → LocalMatch edge χ.val v) := (Nat.card_pi).symm
      _ = Nat.card {s : Routing P // ∀ v, localOK edge χ.val v (s v)} :=
          Nat.card_congr (Equiv.subtypePiEquivPi (p := fun v m => localOK edge χ.val v m)).symm
      _ = _ := card_sub _
  have h2 : ∀ s : Routing P, (if agrees (component edge s ∘ bd) c then
        (Nat.card Q)^closedCount edge bd s else 0) =
      ∑ χ : FixedColor bd c, if (∀ v, localOK edge χ.val v (s v)) then 1 else 0 := by
    intro s
    calc (if agrees (component edge s ∘ bd) c then (Nat.card Q)^closedCount edge bd s else 0)
        = Nat.card (Extension (component edge s ∘ bd) c) := (ext_card _ _).symm
      _ = Nat.card {χ : FixedColor bd c // ∀ v, localOK edge χ.val v (s v)} :=
          (Nat.card_congr (colorEquiv edge bd c s)).symm
      _ = _ := card_sub _
  calc (∑ χ : FixedColor bd c, ∏ v, Nat.card (LocalMatch edge χ.val v))
      = ∑ χ : FixedColor bd c, ∑ s : Routing P,
          if (∀ v, localOK edge χ.val v (s v)) then 1 else 0 :=
        Finset.sum_congr rfl (fun χ _ => h1 χ)
    _ = ∑ s : Routing P, ∑ χ : FixedColor bd c,
          if (∀ v, localOK edge χ.val v (s v)) then 1 else 0 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun s _ => (h2 s).symm)

end Colors

end OMA.P488172

open OMA.S_mo_488172 OMA.S_mo_488172.CelticTransfer OMA.S_mo_488172.CelticColors in
theorem OMA.solution : type_of% @OMA.S_mo_488172.main := by
  have hlen : ∀ n, (configurations (CelticSquare.tiles n)).length = 3^(n*n) := fun n => by
    rw [OMA.P488172.configurations_length, OMA.P488172.tiles_prod]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n g
    rw [hlen, CelticSquare.distribution, OMA.P488172.transfer_coeff]
    push_cast
    rfl
  · intro n
    rw [CelticSquare.distribution, OMA.P488172.transfer_eval_one, hlen]
  · intro α _ b γ w ts g
    exact ⟨OMA.P488172.transfer_coeff b γ ts w g, OMA.P488172.configurations_length ts⟩
  · intro V E B Q P _ _ _ _ edge bd c
    exact OMA.P488172.graph_part edge bd c
