import OMAStatements.S_mo_200762
import Mathlib

open OMA.S_mo_200762

namespace OMA.P_mo_200762

variable {n : ℕ}

def F (w : List (Letter n)) : List (Letter n) := w ++ bar w

lemma length_bar (w : List (Letter n)) : (bar w).length = w.length := by simp [bar]

lemma length_F (w : List (Letter n)) : (F w).length = 2 * w.length := by
  simp [F, length_bar]; ring

lemma length_flatten_F (ws : List (List (Letter n))) :
    ((ws.map F).flatten).length = 2 * (ws.map List.length).sum := by
  induction ws with
  | nil => simp
  | cons w ws ih => simp [length_F, ih]; ring

lemma mk_bar (w : List (Letter n)) : FreeGroup.mk (bar w) = (FreeGroup.mk w)⁻¹ := by
  rw [FreeGroup.inv_mk]; rfl

lemma mk_flatten_F (ws : List (List (Letter n))) : FreeGroup.mk ((ws.map F).flatten) = 1 := by
  induction ws with
  | nil => simp [FreeGroup.one_eq_mk]
  | cons w ws ih =>
    simp only [List.map_cons, List.flatten_cons]
    rw [← FreeGroup.mul_mk, ih, mul_one, F, ← FreeGroup.mul_mk, mk_bar, mul_inv_cancel]

lemma inj_F : ∀ (ws ws' : List (List (Letter n))), ws.map List.length = ws'.map List.length →
    (ws.map F).flatten = (ws'.map F).flatten → ws = ws'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | w :: ws, w' :: ws', h, h' => by
    simp only [List.map_cons, List.cons.injEq, List.flatten_cons] at h h'
    obtain ⟨h1, h2⟩ := List.append_inj h' (by simp [length_F, h.1])
    have hw : w = w' := (List.append_inj h1 h.1).1
    rw [hw, inj_F ws ws' h.2 h2]

lemma triv_eq (t : List (Letter n)) :
    Trivializations t = {ws | (∀ w ∈ ws, w ≠ []) ∧ (ws.map F).flatten = t} := rfl

lemma mem_T2N (N : ℕ) (t : List (Letter n)) :
    t ∈ T2N n N ↔ t.length = 2 * N ∧ FreeGroup.mk t = 1 := by
  simp only [T2N, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨g, rfl⟩, h⟩
    exact ⟨List.length_ofFn, h⟩
  · rintro ⟨hl, h⟩
    refine ⟨⟨fun i => t.get (Fin.cast hl.symm i), ?_⟩, h⟩
    apply List.ext_get <;> simp [hl]


/-- The map from (composition of `N`, word of length `N`) to words of length `2N`. -/
def G {N : ℕ} (p : Composition N × List.Vector (Letter n) N) : List (Letter n) :=
  ((p.2.toList.splitWrtCompositionAux p.1.blocks).map F).flatten

lemma split_lengths {N : ℕ} (p : Composition N × List.Vector (Letter n) N) :
    (p.2.toList.splitWrtCompositionAux p.1.blocks).map List.length = p.1.blocks :=
  List.map_length_splitWrtCompositionAux (by rw [p.1.blocks_sum, List.Vector.toList_length])

lemma split_flatten {N : ℕ} (p : Composition N × List.Vector (Letter n) N) :
    (p.2.toList.splitWrtCompositionAux p.1.blocks).flatten = p.2.toList :=
  List.flatten_splitWrtCompositionAux (by rw [p.1.blocks_sum, List.Vector.toList_length])

lemma G_mem {N : ℕ} (p : Composition N × List.Vector (Letter n) N) : G p ∈ T2N n N := by
  rw [mem_T2N]
  refine ⟨?_, mk_flatten_F _⟩
  rw [G, length_flatten_F, split_lengths, p.1.blocks_sum]

lemma tau_eq {N : ℕ} (t : List (Letter n)) (ht : t.length = 2 * N) :
    tau t = (Finset.univ.filter (fun p : Composition N × List.Vector (Letter n) N => G p = t)).card := by
  rw [tau, ← Set.ncard_coe_finset]
  symm
  apply Set.ncard_congr (fun p _ => p.2.toList.splitWrtCompositionAux p.1.blocks)
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
    rw [triv_eq]
    refine ⟨fun w hw => ?_, hp⟩
    have : w.length ∈ p.1.blocks := by
      rw [← split_lengths p]; exact List.mem_map_of_mem hw
    have := p.1.blocks_pos this
    intro h; rw [h] at this; simp at this
  · intro p q _ _ hpq
    have h1 : p.1 = q.1 := by
      apply Composition.ext
      rw [← split_lengths p, ← split_lengths q, hpq]
    have h2 : p.2 = q.2 := by
      apply List.Vector.toList_injective
      rw [← split_flatten p, ← split_flatten q, hpq]
    exact Prod.ext h1 h2
  · intro ws hws
    rw [triv_eq] at hws
    obtain ⟨hne, hflat⟩ := hws
    have hsum : (ws.map List.length).sum = N := by
      have := length_flatten_F ws
      rw [hflat, ht] at this; omega
    let c : Composition N := ⟨ws.map List.length, by
      intro i hi
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hi
      exact List.length_pos_iff.2 (hne w hw), hsum⟩
    have hlen : ws.flatten.length = N := by rw [List.length_flatten, hsum]
    let u : List.Vector (Letter n) N := ⟨ws.flatten, hlen⟩
    have hsplit : u.toList.splitWrtCompositionAux c.blocks = ws := by
      rw [List.eq_iff_flatten_eq]
      exact ⟨split_flatten (c, u), split_lengths (c, u)⟩
    refine ⟨(c, u), ?_, hsplit⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rw [G, hsplit, hflat]

lemma tau_le {N : ℕ} (t : List (Letter n)) (ht : t.length = 2 * N) : tau t ≤ 2 ^ (N - 1) := by
  rw [tau_eq t ht, ← composition_card, ← Finset.card_univ]
  apply Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _)
  intro p hp q hq hpq
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
  have hs : p.2.toList.splitWrtCompositionAux p.1.blocks =
      q.2.toList.splitWrtCompositionAux q.1.blocks := by
    apply inj_F
    · rw [split_lengths, split_lengths, hpq]
    · exact hp.trans hq.symm
  have h2 : p.2 = q.2 := by
    apply List.Vector.toList_injective
    rw [← split_flatten p, ← split_flatten q, hs]
  exact Prod.ext hpq h2

lemma sum_tau (N : ℕ) :
    ∑ t ∈ T2N n N, tau t = 2 ^ (N - 1) * (2 * n) ^ N := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ :
    Finset (Composition N × List.Vector (Letter n) N))) (t := T2N n N) (f := G)
    (fun p _ => G_mem p)
  rw [Finset.sum_congr rfl (fun t ht => tau_eq (N := N) t ((mem_T2N N t).1 ht).1), ← h,
    Finset.card_univ, Fintype.card_prod, composition_card, card_vector, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, mul_comm n 2]


section extremal

variable (a : Fin n)

/-- `alt a L` is the alternating word `x X x X ...` of length `L`, with `x = (a, true)`. -/
def alt : ℕ → List (Letter n)
  | 0 => []
  | 1 => [(a, true)]
  | L + 2 => (a, true) :: (a, false) :: alt (L)

lemma length_alt : ∀ L, (alt a L).length = L
  | 0 => rfl
  | 1 => rfl
  | L + 2 => by simp [alt, length_alt L]

/-- `(xX)^L`. -/
def xX (L : ℕ) : List (Letter n) := (List.replicate L [(a, true), (a, false)]).flatten

lemma F_alt : ∀ L, F (alt a L) = xX a L
  | 0 => rfl
  | 1 => rfl
  | L + 2 => by
    have ih := F_alt L
    simp only [F] at ih ⊢
    simp only [alt, bar, List.map_cons, List.reverse_cons, Bool.not_true, Bool.not_false]
    have : (List.map (fun c : Letter n => (c.1, !c.2)) (alt a L)).reverse = bar (alt a L) := rfl
    rw [this]
    simp only [List.cons_append, List.append_assoc]
    rw [← List.append_assoc (alt a L), ih, xX, xX, List.replicate_succ, List.flatten_cons,
      List.replicate_succ', List.flatten_append]
    simp

lemma flatten_xX : ∀ Ls : List ℕ, ((Ls.map (xX a)).flatten) = xX a Ls.sum
  | [] => rfl
  | L :: Ls => by
    rw [List.map_cons, List.flatten_cons, flatten_xX Ls, List.sum_cons, xX, xX, xX,
      List.replicate_add, List.flatten_append]

lemma tau_xX (N : ℕ) : tau (xX a N) = 2 ^ (N - 1) := by
  have hlen : (xX a N).length = 2 * N := by simp [xX]; ring
  apply le_antisymm (tau_le _ hlen)
  rw [tau_eq (N := N) _ hlen, ← composition_card, ← Finset.card_univ]
  let u : Composition N → List.Vector (Letter n) N := fun c =>
    ⟨(c.blocks.map (alt a)).flatten, by
      rw [List.length_flatten, List.map_map]
      have : (List.length ∘ alt a) = id := funext (length_alt a)
      rw [this, List.map_id, c.blocks_sum]⟩
  apply Finset.card_le_card_of_injOn (fun c => (c, u c))
  · intro c _
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    have hsplit : (u c).toList.splitWrtCompositionAux c.blocks = c.blocks.map (alt a) := by
      rw [List.eq_iff_flatten_eq]
      refine ⟨split_flatten (c, u c), ?_⟩
      rw [split_lengths (c, u c), List.map_map]
      have : (List.length ∘ alt a) = id := funext (length_alt a)
      rw [this, List.map_id]
    rw [G, hsplit, List.map_map]
    have : (F ∘ alt a) = xX a := funext (F_alt a)
    rw [this, flatten_xX, c.blocks_sum]
  · intro c _ d _ h
    exact congrArg Prod.fst h

end extremal


section zero

variable (a : Fin n)

/-- The word `x x X x x X X X`. -/
def z : List (Letter n) :=
  [(a, true), (a, true), (a, false), (a, true), (a, true), (a, false), (a, false), (a, false)]

lemma mk_z : FreeGroup.mk (z a) = 1 := by
  have e1 : FreeGroup.mk [((a, true) : Letter n)] = FreeGroup.of a := rfl
  have e2 : FreeGroup.mk [((a, false) : Letter n)] = (FreeGroup.of a)⁻¹ := by
    rw [← e1, FreeGroup.inv_mk]; rfl
  have : z a = [(a, true)] ++ [(a, true)] ++ [(a, false)] ++ [(a, true)] ++ [(a, true)] ++
      [(a, false)] ++ [(a, false)] ++ [(a, false)] := rfl
  rw [this]
  simp only [← FreeGroup.mul_mk, e1, e2]
  group

lemma tau_z' (ws : List (List (Letter n))) (hne : ∀ w ∈ ws, w ≠ [])
    (hflat : (ws.map (fun w => w ++ bar w)).flatten = z a) : False := by
  rcases ws with _ | ⟨w, ws⟩
  · simp [z] at hflat
  · have hw := hne w (by simp)
    simp only [List.map_cons, List.flatten_cons] at hflat
    rcases w with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, w⟩⟩⟩⟩⟩
    · exact hw rfl
    · simp [bar, z] at hflat; obtain ⟨rfl, h, -⟩ := hflat; simp at h
    · simp [bar, z] at hflat; obtain ⟨rfl, rfl, -, h, -⟩ := hflat; simp at h
    · simp [bar, z] at hflat; obtain ⟨rfl, rfl, rfl, -, h, -⟩ := hflat; simp at h
    · simp [bar, z] at hflat; obtain ⟨rfl, rfl, rfl, rfl, h, -⟩ := hflat; simp at h
    · have := congrArg List.length hflat
      simp [bar, z] at this
      omega

lemma tau_z : tau (z a) = 0 := by
  have : Trivializations (z a) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro ws ⟨hne, hflat⟩
    exact tau_z' a ws hne hflat
  rw [tau, this, Set.ncard_empty]

end zero

end OMA.P_mo_200762

theorem OMA.solution : type_of% @OMA.S_mo_200762.main := by
  intro n hn
  have a : Fin n := ⟨0, hn⟩
  refine ⟨⟨OMA.P_mo_200762.z a, OMA.P_mo_200762.mk_z a, OMA.P_mo_200762.tau_z a⟩, ?_⟩
  intro N _
  refine ⟨fun t ht => OMA.P_mo_200762.tau_le t ht, ?_, OMA.P_mo_200762.sum_tau N⟩
  refine ⟨OMA.P_mo_200762.xX a N, ?_, OMA.P_mo_200762.tau_xX a N⟩
  rw [OMA.P_mo_200762.mem_T2N]
  refine ⟨by simp [OMA.P_mo_200762.xX]; ring, ?_⟩
  have : OMA.P_mo_200762.xX a N =
      ((List.replicate N [(a, true)]).map OMA.P_mo_200762.F).flatten := by
    rw [List.map_replicate]; rfl
  rw [this]
  exact OMA.P_mo_200762.mk_flatten_F _
