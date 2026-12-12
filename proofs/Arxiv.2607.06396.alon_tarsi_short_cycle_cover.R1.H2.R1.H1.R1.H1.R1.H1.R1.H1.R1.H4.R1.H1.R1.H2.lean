import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1

namespace OMA.P_alon_tarsi_n12

open Finset SimpleGraph

private abbrev TaitColorable {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ c : Sym2 V → Fin 3, ∀ v, Set.InjOn c ↑(G.incidenceFinset v)

private lemma tait_of_comap {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin n ≃ Fin n) (h : TaitColorable (G.comap e)) : TaitColorable G := by
  obtain ⟨c, hc⟩ := h
  let f := e.symm.toEmbedding.sym2Map
  refine ⟨c ∘ f, fun v => ?_⟩
  have hmem (a : Sym2 (Fin n)) (ha : a ∈ G.incidenceFinset v) :
      f a ∈ (G.comap e).incidenceFinset (e.symm v) := by
    rw [G.incidenceFinset_eq_filter, Finset.mem_filter] at ha
    rw [(G.comap e).incidenceFinset_eq_filter, Finset.mem_filter]
    constructor
    · induction a using Sym2.ind with
      | h x y =>
        rw [SimpleGraph.mem_edgeFinset] at ha ⊢
        change G.Adj (e (e.symm x)) (e (e.symm y))
        simpa using ha.1
    · exact Sym2.mem_map.mpr ⟨v, ha.2, rfl⟩
  intro a ha b hb he
  exact f.injective (hc (e.symm v) (hmem a ha) (hmem b hb) he)

private lemma tait_of_sym_col {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (col : Fin n → Fin n → Fin 3) (hcol_sym : ∀ u v, col u v = col v u)
    (hcol_inj : ∀ u v w, G.Adj u v → G.Adj u w → v ≠ w → col u v ≠ col u w) :
    TaitColorable G := by
  let c : Sym2 (Fin n) → Fin 3 := Sym2.lift ⟨col, hcol_sym⟩
  refine ⟨c, fun u x hx y hy hxy => ?_⟩
  have unpack : ∀ s ∈ G.incidenceFinset u, ∃ v, s = s(u, v) ∧ G.Adj u v := by
    intro s hs
    rw [SimpleGraph.incidenceFinset_eq_filter, Finset.mem_filter] at hs
    obtain ⟨hs_e, hu_s⟩ := hs
    induction s using Sym2.ind with
    | h a b =>
      have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp hs_e
      rcases Sym2.mem_iff.mp hu_s with rfl | rfl
      · exact ⟨b, rfl, hab⟩
      · exact ⟨a, Sym2.eq_swap, hab.symm⟩
  obtain ⟨v, rfl, huv⟩ := unpack x hx
  obtain ⟨w, rfl, huw⟩ := unpack y hy
  change col u v = col u w at hxy
  by_contra hne
  have hvw : v ≠ w := fun h => hne (by subst h; rfl)
  exact hcol_inj u v w huv huw hvw hxy

private lemma sym_col_of_tait {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : TaitColorable G) :
    ∃ col : Fin n → Fin n → Fin 3,
      (∀ u v, col u v = col v u) ∧
      (∀ u v w, G.Adj u v → G.Adj u w → v ≠ w → col u v ≠ col u w) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun u v => c s(u, v), fun u v => congrArg c Sym2.eq_swap, fun u v w huv huw hvw heq => ?_⟩
  have hv : s(u, v) ∈ G.incidenceFinset u := by
    rw [SimpleGraph.incidenceFinset_eq_filter, Finset.mem_filter]
    exact ⟨SimpleGraph.mem_edgeFinset.mpr huv, Sym2.mem_mk_left u v⟩
  have hw : s(u, w) ∈ G.incidenceFinset u := by
    rw [SimpleGraph.incidenceFinset_eq_filter, Finset.mem_filter]
    exact ⟨SimpleGraph.mem_edgeFinset.mpr huw, Sym2.mem_mk_left u w⟩
  have hs := hc u hv hw heq
  rcases Sym2.eq_iff.mp hs with ⟨_, rfl⟩ | ⟨_, hvu⟩
  · exact hvw rfl
  · exact huv.ne hvu.symm

private lemma comap_degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin n ≃ Fin n) (v : Fin n) :
    (G.comap e).degree v = G.degree (e v) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
  · intro w hw
    exact (G.mem_neighborFinset _ _).mpr (((G.comap e).mem_neighborFinset v w).mp hw)
  · intro w1 _ w2 _ h; exact e.injective h
  · intro u hu
    refine ⟨e.symm u, (SimpleGraph.mem_neighborFinset _ _ _).mpr ?_, e.apply_symm_apply u⟩
    change G.Adj (e v) (e (e.symm u))
    rw [e.apply_symm_apply]
    exact (G.mem_neighborFinset _ _).mp hu

private lemma comap_cliqueFree {n : ℕ} (G : SimpleGraph (Fin n)) (e : Fin n ≃ Fin n)
    (h : G.CliqueFree 3) : (G.comap e).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  exact h {e a, e b, e c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

private lemma not_triangle {V : Type*} [DecidableEq V] {G : SimpleGraph V} (htri : G.CliqueFree 3)
    {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False :=
  htri {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

private lemma card_eq_one_ex {α : Type*} [DecidableEq α] {s : Finset α} (h : s.card = 1) :
    ∃ a, s = {a} := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  refine ⟨a, ?_⟩
  have he : (s.erase a).card = 0 := by rw [Finset.card_erase_of_mem ha, h]
  have hemp : s.erase a = ∅ := Finset.card_eq_zero.mp he
  ext x
  simp only [Finset.mem_singleton]
  constructor
  · intro hxs
    by_contra hxa
    have hmem : x ∈ s.erase a := Finset.mem_erase.mpr ⟨hxa, hxs⟩
    rw [hemp] at hmem
    simp at hmem
  · rintro rfl
    exact ha

private lemma card_eq_two_ex {α : Type*} [DecidableEq α] {s : Finset α} (h : s.card = 2) :
    ∃ a b, a ≠ b ∧ s = {a, b} := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have he : (s.erase a).card = 1 := by rw [Finset.card_erase_of_mem ha, h]
  obtain ⟨b, hb⟩ := card_eq_one_ex he
  have hba : b ≠ a := by
    have hmem : b ∈ s.erase a := by rw [hb]; simp
    exact (Finset.mem_erase.mp hmem).1
  refine ⟨a, b, hba.symm, ?_⟩
  ext x
  by_cases hxa : x = a
  · subst hxa; simp [ha]
  · have hiff : x ∈ s ↔ x ∈ s.erase a := by simp [Finset.mem_erase, hxa]
    rw [hiff, hb]; simp [hxa]

private lemma card_eq_three_ex {α : Type*} [DecidableEq α] {s : Finset α} (h : s.card = 3) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ s = {a, b, c} := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have he : (s.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha, h]
  obtain ⟨b, c, hbc, hbc_eq⟩ := card_eq_two_ex he
  have hba : b ≠ a := by
    have hmem : b ∈ s.erase a := by rw [hbc_eq]; simp
    exact (Finset.mem_erase.mp hmem).1
  have hca : c ≠ a := by
    have hmem : c ∈ s.erase a := by rw [hbc_eq]; simp
    exact (Finset.mem_erase.mp hmem).1
  refine ⟨a, b, c, hba.symm, hca.symm, hbc, ?_⟩
  ext x
  by_cases hxa : x = a
  · subst hxa; simp [ha]
  · have hiff : x ∈ s ↔ x ∈ s.erase a := by simp [Finset.mem_erase, hxa]
    rw [hiff, hbc_eq]; simp [hxa]

private lemma card_eq_four_ex {α : Type*} [DecidableEq α] {s : Finset α} (h : s.card = 4) :
    ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ s = {a, b, c, d} := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have he : (s.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha, h]
  obtain ⟨b, c, d, hbc, hbd, hcd, hbcd⟩ := card_eq_three_ex he
  have hba : b ≠ a := (Finset.mem_erase.mp (by rw [hbcd]; simp : b ∈ s.erase a)).1
  have hca : c ≠ a := (Finset.mem_erase.mp (by rw [hbcd]; simp : c ∈ s.erase a)).1
  have hda : d ≠ a := (Finset.mem_erase.mp (by rw [hbcd]; simp : d ∈ s.erase a)).1
  refine ⟨a, b, c, d, hba.symm, hca.symm, hda.symm, hbc, hbd, hcd, ?_⟩
  ext x
  by_cases hxa : x = a
  · subst hxa; simp [ha]
  · have hiff : x ∈ s ↔ x ∈ s.erase a := by simp [Finset.mem_erase, hxa]
    rw [hiff, hbcd]; simp [hxa]

private lemma third_neighbor {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) {u a b : Fin n} (hab : a ≠ b)
    (hua : G.Adj u a) (hub : G.Adj u b) :
    ∃ c : Fin n, c ≠ a ∧ c ≠ b ∧ G.Adj u c ∧ ∀ v, G.Adj u v ↔ v = a ∨ v = b ∨ v = c := by
  have hm1 : a ∈ G.neighborFinset u := (G.mem_neighborFinset u a).mpr hua
  have hm2 : b ∈ (G.neighborFinset u).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, (G.mem_neighborFinset u b).mpr hub⟩
  have hcard : (((G.neighborFinset u).erase a).erase b).card = 1 := by
    rw [Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem hm1,
      G.card_neighborFinset_eq_degree, hdeg u]
  obtain ⟨c, hc⟩ := card_eq_one_ex hcard
  have hcm : c ∈ ((G.neighborFinset u).erase a).erase b := by rw [hc]; simp
  have hcb : c ≠ b := (Finset.mem_erase.mp hcm).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hcm).2).1
  have huc : G.Adj u c := (G.mem_neighborFinset u c).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hcm).2).2
  refine ⟨c, hca, hcb, huc, fun v => ?_⟩
  by_cases hva : v = a
  · subst hva; simp [hua]
  · by_cases hvb : v = b
    · subst hvb; simp [hub]
    · have hiff : G.Adj u v ↔ v ∈ ((G.neighborFinset u).erase a).erase b := by
        simp [Finset.mem_erase, SimpleGraph.mem_neighborFinset, hva, hvb]
      rw [hiff, hc]
      simp [hva, hvb]

private lemma other_two_neighbors {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) {u a : Fin n} (hua : G.Adj u a) :
    ∃ b c : Fin n, b ≠ c ∧ b ≠ a ∧ c ≠ a ∧ G.Adj u b ∧ G.Adj u c ∧
      ∀ v, G.Adj u v ↔ v = a ∨ v = b ∨ v = c := by
  have hm1 : a ∈ G.neighborFinset u := (G.mem_neighborFinset u a).mpr hua
  have hcard : ((G.neighborFinset u).erase a).card = 2 := by
    rw [Finset.card_erase_of_mem hm1, G.card_neighborFinset_eq_degree, hdeg u]
  obtain ⟨b, c, hbc, hN⟩ := card_eq_two_ex hcard
  have hbm : b ∈ (G.neighborFinset u).erase a := by rw [hN]; simp
  have hcm : c ∈ (G.neighborFinset u).erase a := by rw [hN]; simp
  have hba : b ≠ a := (Finset.mem_erase.mp hbm).1
  have hca : c ≠ a := (Finset.mem_erase.mp hcm).1
  have hub : G.Adj u b := (G.mem_neighborFinset u b).mp (Finset.mem_erase.mp hbm).2
  have huc : G.Adj u c := (G.mem_neighborFinset u c).mp (Finset.mem_erase.mp hcm).2
  refine ⟨b, c, hbc, hba, hca, hub, huc, fun v => ?_⟩
  by_cases hva : v = a
  · subst hva; simp [hua]
  · have hiff : G.Adj u v ↔ v ∈ (G.neighborFinset u).erase a := by
      simp [Finset.mem_erase, SimpleGraph.mem_neighborFinset, hva]
    rw [hiff, hN]
    simp [hva]

private def listGet {α : Type*} (d : α) : List α → ℕ → α
  | [], _ => d
  | a :: _, 0 => a
  | _ :: t, i + 1 => listGet d t i

private lemma perm_extend_step {n k : ℕ} (hk : k < n) (e : Fin n ≃ Fin n) (x : Fin n)
    (hx : ∀ i : Fin n, i.val < k → e i ≠ x) :
    ∃ e' : Fin n ≃ Fin n,
      (∀ i : Fin n, i.val < k → e' i = e i) ∧ e' ⟨k, hk⟩ = x := by
  let e' : Fin n ≃ Fin n := (Equiv.swap ⟨k, hk⟩ (e.symm x)).trans e
  refine ⟨e', ?_, ?_⟩
  · intro i hi
    have h1 : i ≠ ⟨k, hk⟩ := fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega
    have h2 : i ≠ e.symm x := fun h => hx i hi (by rw [h, Equiv.apply_symm_apply])
    simp only [e', Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
  · simp only [e', Equiv.trans_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]

private lemma exists_perm_of_inj {n : ℕ} :
    ∀ {k : ℕ} (hk : k ≤ n) (f : Fin k → Fin n), Function.Injective f →
      ∃ e : Fin n ≃ Fin n, ∀ i : Fin k, e ⟨i.val, by omega⟩ = f i
  | 0, _, _, _ => ⟨Equiv.refl (Fin n), fun i => Fin.elim0 i⟩
  | k + 1, hk, f, hf => by
    obtain ⟨e, he⟩ := exists_perm_of_inj (by omega : k ≤ n)
      (fun i : Fin k => f ⟨i.val, by omega⟩)
      (fun a b hab => Fin.ext (by
        have h := congrArg Fin.val (hf hab)
        simpa using h))
    have hx : ∀ i : Fin n, i.val < k → e i ≠ f ⟨k, Nat.lt_succ_self k⟩ := by
      intro i hi heq
      have h1 : e i = f ⟨i.val, by omega⟩ := by
        have h := he ⟨i.val, hi⟩
        simpa using h
      have h2 := congrArg Fin.val (hf (h1.symm.trans heq))
      dsimp only at h2
      omega
    obtain ⟨e', he', hk'⟩ := perm_extend_step (by omega : k < n) e (f ⟨k, Nat.lt_succ_self k⟩) hx
    refine ⟨e', fun i => ?_⟩
    by_cases hlt : i.val < k
    · rw [he' ⟨i.val, by omega⟩ hlt]
      exact he ⟨i.val, hlt⟩
    · have hi : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
      subst hi
      exact hk'

private lemma nodup_listGet_inj {α : Type*} (d : α) :
    ∀ (l : List α), l.Nodup →
      ∀ i j, i < l.length → j < l.length → listGet d l i = listGet d l j → i = j
  | [], _, _, _, hi, _, _ => by simp at hi
  | a :: t, hnd, i, j, hi, hj, heq => by
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    have hmem : ∀ (l : List α) (k : ℕ), k < l.length → listGet d l k ∈ l := by
      intro l
      induction l with
      | nil => intro k hk; simp at hk
      | cons x xs ih =>
        intro k hk
        cases k with
        | zero => exact List.mem_cons_self
        | succ k' => exact List.mem_cons_of_mem x (ih k' (by simp at hk; omega))
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        exfalso
        dsimp only [listGet] at heq
        exact ha (heq ▸ hmem t j' (by simp at hj; omega))
    | succ i' =>
      cases j with
      | zero =>
        exfalso
        dsimp only [listGet] at heq
        exact ha (heq.symm ▸ hmem t i' (by simp at hi; omega))
      | succ j' =>
        congr 1
        exact nodup_listGet_inj d t ht i' j' (by simp at hi; omega) (by simp at hj; omega) heq

private lemma exists_equiv_prefix {n : ℕ} [NeZero n] (l : List (Fin n)) (hnd : l.Nodup) :
    ∃ e : Fin n ≃ Fin n, ∀ i : Fin n, i.val < l.length → e i = listGet 0 l i.val := by
  have hlen : l.length ≤ n := by
    have h1 := List.toFinset_card_of_nodup hnd
    have h2 : l.toFinset.card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
    rw [Fintype.card_fin] at h2
    omega
  obtain ⟨e, he⟩ := exists_perm_of_inj hlen (fun i : Fin l.length => listGet 0 l i.val)
    (fun a b hab => Fin.ext (nodup_listGet_inj 0 l hnd a.val b.val a.isLt b.isLt hab))
  exact ⟨e, fun i hi => by
    have h := he ⟨i.val, hi⟩
    simpa using h⟩

-- Zero-WFR structural edge-enumeration & Tait backtracker engine

private def hasEdge (chosen : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  chosen.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

private def degOf (es : List (ℕ × ℕ)) (u : ℕ) : ℕ :=
  (es.filter fun e => e.1 == u || e.2 == u).length

private def neighborsOf : List (ℕ × ℕ) → ℕ → List ℕ
  | [], _ => []
  | (a, b) :: t, u =>
    if a == u then b :: neighborsOf t u
    else if b == u then a :: neighborsOf t u
    else neighborsOf t u

private def hasC34 (chosen : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  let nu := neighborsOf chosen u
  let nv := neighborsOf chosen v
  nu.any fun w1 => nv.any fun w2 => (w1 == w2) || hasEdge chosen w1 w2

private def findTait : List (ℕ × ℕ) → ℕ → Option (List ((ℕ × ℕ) × Fin 3))
  | [], _ => some []
  | (u, v) :: rest, used =>
    let forb := ((used >>> (3 * u)) &&& 7) ||| ((used >>> (3 * v)) &&& 7)
    let tryColor (c : Fin 3) : Option (List ((ℕ × ℕ) × Fin 3)) :=
      let bit := 1 <<< c.val
      if (forb &&& bit) == 0 then
        let nused := used ||| (bit <<< (3 * u)) ||| (bit <<< (3 * v))
        match findTait rest nused with
        | none => none
        | some sol => some (((u, v), c) :: sol)
      else none
    match tryColor 0 with
    | some sol => some sol
    | none =>
      match tryColor 1 with
      | some sol => some sol
      | none => tryColor 2

private def pairListEq : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], [] => true
  | a :: as, b :: bs => (a.1 == b.1 && a.2 == b.2) && pairListEq as bs
  | _, _ => false

private lemma pairListEq_sound : ∀ {l1 l2 : List (ℕ × ℕ)}, pairListEq l1 l2 = true → l1 = l2
  | [], [], _ => rfl
  | _ :: _, [], h => by simp [pairListEq] at h
  | [], _ :: _, h => by simp [pairListEq] at h
  | a :: as, b :: bs, h => by
    dsimp only [pairListEq] at h
    have h1 := (Bool.and_eq_true _ _).mp h
    have h2 := (Bool.and_eq_true _ _).mp h1.1
    have ha : a = b := Prod.ext (beq_iff_eq.mp h2.1) (beq_iff_eq.mp h2.2)
    rw [ha, pairListEq_sound h1.2]

private def verifyTait (chosen : List (ℕ × ℕ)) (sol : List ((ℕ × ℕ) × Fin 3)) : Bool :=
  pairListEq (sol.map Prod.fst) chosen &&
  sol.all fun p1 =>
    sol.all fun p2 =>
      (p1.1.1 == p2.1.1 && p1.1.2 == p2.1.2) ||
      (!(p1.1.1 == p2.1.1 || p1.1.1 == p2.1.2 || p1.1.2 == p2.1.1 || p1.1.2 == p2.1.2)) ||
      (p1.2 != p2.2)

private def colOfList (sol : List ((ℕ × ℕ) × Fin 3)) (u v : ℕ) : Fin 3 :=
  let a := min u v
  let b := max u v
  match sol.find? (fun p => p.1.1 == a && p.1.2 == b) with
  | some p => p.2
  | none => 0

private lemma colOfList_sym (sol : List ((ℕ × ℕ) × Fin 3)) (u v : ℕ) :
    colOfList sol u v = colOfList sol v u := by
  dsimp only [colOfList]
  rw [min_comm, max_comm]

private lemma find?_eq_some_of_nodup {α : Type*} :
    ∀ (l : List ((ℕ × ℕ) × α)), (l.map Prod.fst).Nodup →
      ∀ {p : (ℕ × ℕ) × α}, p ∈ l →
        l.find? (fun q => q.1.1 == p.1.1 && q.1.2 == p.1.2) = some p
  | [], _, _, hp => by cases hp
  | q :: qs, hnd, p, hp => by
    obtain ⟨hq_not, hqs_nd⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hp with rfl | hmem
    · simp [List.find?]
    · have hne : q.1 ≠ p.1 := fun heq => hq_not (heq ▸ List.mem_map.mpr ⟨p, hmem, rfl⟩)
      have hbf : (q.1.1 == p.1.1 && q.1.2 == p.1.2) = false := by
        cases h1 : (q.1.1 == p.1.1)
        · rfl
        · cases h2 : (q.1.2 == p.1.2)
          · rfl
          · exfalso; exact hne (Prod.ext (beq_iff_eq.mp h1) (beq_iff_eq.mp h2))
      simp only [List.find?, hbf]
      exact find?_eq_some_of_nodup qs hqs_nd hmem

private lemma verifyTait_sound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (chosen : List (ℕ × ℕ)) (sol : List ((ℕ × ℕ) × Fin 3))
    (hnd : chosen.Nodup)
    (hadj : ∀ u v : Fin n, G.Adj u v → (min u.val v.val, max u.val v.val) ∈ chosen)
    (hver : verifyTait chosen sol = true) :
    TaitColorable G := by
  dsimp only [verifyTait] at hver
  have hsp := (Bool.and_eq_true _ _).mp hver
  have hmap : sol.map Prod.fst = chosen := pairListEq_sound hsp.1
  have hall : ∀ p1 ∈ sol, ∀ p2 ∈ sol,
      ((p1.1.1 == p2.1.1 && p1.1.2 == p2.1.2) ||
       (!(p1.1.1 == p2.1.1 || p1.1.1 == p2.1.2 || p1.1.2 == p2.1.1 || p1.1.2 == p2.1.2)) ||
       (p1.2 != p2.2)) = true := fun p1 hp1 p2 hp2 =>
    List.all_eq_true.mp (List.all_eq_true.mp hsp.2 p1 hp1) p2 hp2
  apply tait_of_sym_col G (fun u v => colOfList sol u.val v.val) (fun u v => colOfList_sym sol u.val v.val)
  intro u v w huv huw hvw heq
  have h1m : (min u.val v.val, max u.val v.val) ∈ sol.map Prod.fst := hmap ▸ hadj u v huv
  have h2m : (min u.val w.val, max u.val w.val) ∈ sol.map Prod.fst := hmap ▸ hadj u w huw
  obtain ⟨p1, hp1_mem, hp1_eq⟩ := List.mem_map.mp h1m
  obtain ⟨p2, hp2_mem, hp2_eq⟩ := List.mem_map.mp h2m
  have hcol1 : colOfList sol u.val v.val = p1.2 := by
    dsimp only [colOfList]
    have h1a : min u.val v.val = p1.1.1 := congrArg Prod.fst hp1_eq.symm
    have h1b : max u.val v.val = p1.1.2 := congrArg Prod.snd hp1_eq.symm
    rw [h1a, h1b, find?_eq_some_of_nodup sol (hmap ▸ hnd) hp1_mem]
  have hcol2 : colOfList sol u.val w.val = p2.2 := by
    dsimp only [colOfList]
    have h2a : min u.val w.val = p2.1.1 := congrArg Prod.fst hp2_eq.symm
    have h2b : max u.val w.val = p2.1.2 := congrArg Prod.snd hp2_eq.symm
    rw [h2a, h2b, find?_eq_some_of_nodup sol (hmap ▸ hnd) hp2_mem]
  have hne_pair : p1.1 ≠ p2.1 := by
    intro hpeq
    rw [hp1_eq, hp2_eq] at hpeq
    have hmin := congrArg Prod.fst hpeq
    have hmax := congrArg Prod.snd hpeq
    have hv_val : v.val = w.val := by omega
    exact hvw (Fin.ext hv_val)
  have htouch : (p1.1.1 == p2.1.1 || p1.1.1 == p2.1.2 || p1.1.2 == p2.1.1 || p1.1.2 == p2.1.2) = true := by
    have h1u : p1.1.1 = u.val ∨ p1.1.2 = u.val := by
      have h1a : p1.1.1 = min u.val v.val := congrArg Prod.fst hp1_eq
      have h1b : p1.1.2 = max u.val v.val := congrArg Prod.snd hp1_eq
      omega
    have h2u : p2.1.1 = u.val ∨ p2.1.2 = u.val := by
      have h2a : p2.1.1 = min u.val w.val := congrArg Prod.fst hp2_eq
      have h2b : p2.1.2 = max u.val w.val := congrArg Prod.snd hp2_eq
      omega
    rcases h1u with h1 | h1 <;> rcases h2u with h2 | h2 <;> simp [h1, h2]
  have hok := hall p1 hp1_mem p2 hp2_mem
  have h1f : (p1.1.1 == p2.1.1 && p1.1.2 == p2.1.2) = false := by
    cases ha : (p1.1.1 == p2.1.1)
    · rfl
    · cases hb : (p1.1.2 == p2.1.2)
      · rfl
      · exfalso; exact hne_pair (Prod.ext (beq_iff_eq.mp ha) (beq_iff_eq.mp hb))
  rw [h1f, htouch] at hok
  simp only [Bool.not_true, Bool.false_or] at hok
  rw [hcol1, hcol2] at heq
  exact (bne_iff_ne.mp hok) heq

private def checkAllDeg3 (n : ℕ) (chosen : List (ℕ × ℕ)) : Bool :=
  (List.range n).all fun v => degOf chosen v == 3

private def checkEdges (n : ℕ) (g5 : Bool) (chosen : List (ℕ × ℕ)) : List (ℕ × ℕ) → Bool
  | [] =>
    if !checkAllDeg3 n chosen then true
    else match findTait chosen 0 with
      | none => false
      | some sol => verifyTait chosen sol
  | (u, v) :: tail =>
    let du := degOf chosen u
    let dv := degOf chosen v
    let addOk :=
      if decide (du < 3) && decide (dv < 3) && (!g5 || !hasC34 chosen u v) then
        checkEdges n g5 ((u, v) :: chosen) tail
      else true
    let skipOk :=
      if decide (3 ≤ du + degOf tail u) && decide (3 ≤ dv + degOf tail v) then
        checkEdges n g5 chosen tail
      else true
    addOk && skipOk

private lemma mem_neighborsOf_iff :
    ∀ (chosen : List (ℕ × ℕ)) (u w : ℕ),
      w ∈ neighborsOf chosen u ↔ ∃ e ∈ chosen, (e.1 = u ∧ e.2 = w) ∨ (e.1 = w ∧ e.2 = u)
  | [], _, _ => by simp [neighborsOf]
  | (a, b) :: t, u, w => by
    dsimp only [neighborsOf]
    by_cases ha : a = u
    · subst ha
      rw [beq_self_eq_true, if_pos rfl, List.mem_cons, mem_neighborsOf_iff t a w]
      constructor
      · rintro (hw | ⟨e, he, h⟩)
        · exact ⟨(a, b), List.mem_cons_self, Or.inl ⟨rfl, hw.symm⟩⟩
        · exact ⟨e, List.mem_cons_of_mem _ he, h⟩
      · rintro ⟨e, he, h⟩
        rcases List.mem_cons.mp he with rfl | hmem
        · dsimp only at h
          rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl h2.symm
          · exact Or.inl (h1.symm.trans h2.symm)
        · exact Or.inr ⟨e, hmem, h⟩
    · have hba : (a == u) = false := beq_eq_false_iff_ne.mpr ha
      rw [hba, if_neg Bool.false_ne_true]
      by_cases hb : b = u
      · subst hb
        rw [beq_self_eq_true, if_pos rfl, List.mem_cons, mem_neighborsOf_iff t b w]
        constructor
        · rintro (hw | ⟨e, he, h⟩)
          · exact ⟨(a, b), List.mem_cons_self, Or.inr ⟨hw.symm, rfl⟩⟩
          · exact ⟨e, List.mem_cons_of_mem _ he, h⟩
        · rintro ⟨e, he, h⟩
          rcases List.mem_cons.mp he with rfl | hmem
          · dsimp only at h
            rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact absurd h1 ha
            · exact Or.inl h1.symm
          · exact Or.inr ⟨e, hmem, h⟩
      · have hbb : (b == u) = false := beq_eq_false_iff_ne.mpr hb
        rw [hbb, if_neg Bool.false_ne_true, mem_neighborsOf_iff t u w]
        constructor
        · rintro ⟨e, he, h⟩; exact ⟨e, List.mem_cons_of_mem _ he, h⟩
        · rintro ⟨e, he, h⟩
          rcases List.mem_cons.mp he with rfl | hmem
          · dsimp only at h
            rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact absurd h1 ha
            · exact absurd h2 hb
          · exact ⟨e, hmem, h⟩

private lemma hasEdge_iff (chosen : List (ℕ × ℕ)) (u v : ℕ) :
    hasEdge chosen u v = true ↔ ∃ e ∈ chosen, (e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u) := by
  dsimp only [hasEdge]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨e, he, h⟩
    rcases (Bool.or_eq_true _ _).mp h with h1 | h2
    · have hp := (Bool.and_eq_true _ _).mp h1
      exact ⟨e, he, Or.inl ⟨beq_iff_eq.mp hp.1, beq_iff_eq.mp hp.2⟩⟩
    · have hp := (Bool.and_eq_true _ _).mp h2
      exact ⟨e, he, Or.inr ⟨beq_iff_eq.mp hp.1, beq_iff_eq.mp hp.2⟩⟩
  · rintro ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨e, he, by simp [h1, h2]⟩
    · exact ⟨e, he, by simp [h1, h2]⟩

private lemma degOf_append (l1 l2 : List (ℕ × ℕ)) (u : ℕ) :
    degOf (l1 ++ l2) u = degOf l1 u + degOf l2 u := by
  dsimp only [degOf]
  rw [List.filter_append, List.length_append]

private lemma degOf_le_card_erase {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (chosen : List (ℕ × ℕ)) (hnd : chosen.Nodup)
    (hord : ∀ e ∈ chosen, e.1 < e.2 ∧ e.2 < n)
    (hsub : ∀ e ∈ chosen, ∃ (hu : e.1 < n) (hv : e.2 < n), G.Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩)
    (u v : Fin n) (huv_not : (min u.val v.val, max u.val v.val) ∉ chosen) :
    degOf chosen u.val ≤ ((G.neighborFinset u).erase v).card := by
  let filt := chosen.filter fun e => e.1 == u.val || e.2 == u.val
  have hfilt_nd : filt.Nodup := hnd.filter _
  rw [show degOf chosen u.val = filt.toFinset.card from (List.toFinset_card_of_nodup hfilt_nd).symm]
  have hmem_other : ∀ e ∈ filt.toFinset, (if e.1 = u.val then e.2 else e.1) < n := by
    intro e he
    have hec : e ∈ chosen := (List.mem_filter.mp (List.mem_toFinset.mp he)).1
    have ho := hord e hec
    split_ifs <;> omega
  let f : (e : ℕ × ℕ) → e ∈ filt.toFinset → Fin n :=
    fun e he => ⟨if e.1 = u.val then e.2 else e.1, hmem_other e he⟩
  refine Finset.card_le_card_of_injOn (fun e =>
    if he : e ∈ filt.toFinset then f e he else u) ?_ ?_
  · intro e he
    rw [Finset.mem_coe] at he
    dsimp only
    rw [dif_pos he, Finset.mem_coe]
    have hfl := List.mem_filter.mp (List.mem_toFinset.mp he)
    have hec := hfl.1
    have htouch : e.1 = u.val ∨ e.2 = u.val := by
      rcases (Bool.or_eq_true _ _).mp hfl.2 with h1 | h2
      · exact Or.inl (beq_iff_eq.mp h1)
      · exact Or.inr (beq_iff_eq.mp h2)
    have ho := hord e hec
    obtain ⟨h1lt, h2lt, hadj⟩ := hsub e hec
    refine Finset.mem_erase.mpr ⟨?_, (G.mem_neighborFinset u _).mpr ?_⟩
    · intro hfv
      have hval : (if e.1 = u.val then e.2 else e.1) = v.val := congrArg Fin.val hfv
      apply huv_not
      have he_eq : e = (min u.val v.val, max u.val v.val) := by
        rcases htouch with h1 | h2
        · rw [if_pos h1] at hval
          exact Prod.ext (by omega) (by omega)
        · have h1ne : e.1 ≠ u.val := by omega
          rw [if_neg h1ne] at hval
          exact Prod.ext (by omega) (by omega)
      exact he_eq ▸ hec
    · rcases htouch with h1 | h2
      · have hfeq : f e he = ⟨e.2, h2lt⟩ := Fin.ext (by dsimp only [f]; rw [if_pos h1])
        have hueq : u = ⟨e.1, h1lt⟩ := Fin.ext h1.symm
        rw [hfeq, hueq]; exact hadj
      · have h1ne : e.1 ≠ u.val := by omega
        have hfeq : f e he = ⟨e.1, h1lt⟩ := Fin.ext (by dsimp only [f]; rw [if_neg h1ne])
        have hueq : u = ⟨e.2, h2lt⟩ := Fin.ext h2.symm
        rw [hfeq, hueq]; exact hadj.symm
  · intro e1 he1 e2 he2 hfeq
    rw [Finset.mem_coe] at he1 he2
    dsimp only at hfeq
    rw [dif_pos he1, dif_pos he2] at hfeq
    have hval := congrArg Fin.val hfeq
    dsimp only [f] at hval
    have hfl1 := List.mem_filter.mp (List.mem_toFinset.mp he1)
    have hfl2 := List.mem_filter.mp (List.mem_toFinset.mp he2)
    have ho1 := hord e1 hfl1.1
    have ho2 := hord e2 hfl2.1
    have ht1 : e1.1 = u.val ∨ e1.2 = u.val := by
      rcases (Bool.or_eq_true _ _).mp hfl1.2 with h | h
      · exact Or.inl (beq_iff_eq.mp h)
      · exact Or.inr (beq_iff_eq.mp h)
    have ht2 : e2.1 = u.val ∨ e2.2 = u.val := by
      rcases (Bool.or_eq_true _ _).mp hfl2.2 with h | h
      · exact Or.inl (beq_iff_eq.mp h)
      · exact Or.inr (beq_iff_eq.mp h)
    rcases ht1 with h1 | h1 <;> rcases ht2 with h2 | h2
    · rw [if_pos h1, if_pos h2] at hval; exact Prod.ext (by omega) hval
    · rw [if_pos h1, if_neg (by omega : e2.1 ≠ u.val)] at hval; omega
    · rw [if_neg (by omega : e1.1 ≠ u.val), if_pos h2] at hval; omega
    · rw [if_neg (by omega : e1.1 ≠ u.val), if_neg (by omega : e2.1 ≠ u.val)] at hval
      exact Prod.ext hval (by omega)

private lemma degree_le_degOf_of_cov {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (es : List (ℕ × ℕ)) (u : Fin n)
    (hcov : ∀ w : Fin n, G.Adj u w → (min u.val w.val, max u.val w.val) ∈ es) :
    G.degree u ≤ degOf es u.val := by
  rw [← G.card_neighborFinset_eq_degree]
  let filt := es.filter fun e => e.1 == u.val || e.2 == u.val
  have hle : filt.toFinset.card ≤ filt.length := List.toFinset_card_le filt
  refine le_trans ?_ hle
  refine Finset.card_le_card_of_injOn (fun w : Fin n => (min u.val w.val, max u.val w.val)) ?_ ?_
  · intro w hw
    have huw : G.Adj u w := (G.mem_neighborFinset u w).mp hw
    have hmem := hcov w huw
    refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hmem, ?_⟩)
    by_cases hlt : u.val ≤ w.val
    · simp [min_eq_left hlt]
    · simp [max_eq_left (Nat.le_of_not_le hlt)]
  · intro w1 _ w2 _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only at h1 h2
    exact Fin.ext (by omega)

private lemma degOf_eq_degree_of_exact {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (chosen : List (ℕ × ℕ)) (hnd : chosen.Nodup)
    (hord : ∀ e ∈ chosen, e.1 < e.2 ∧ e.2 < n)
    (hsub : ∀ e ∈ chosen, ∃ (hu : e.1 < n) (hv : e.2 < n), G.Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩)
    (hcov : ∀ u v : Fin n, u.val < v.val → G.Adj u v → (u.val, v.val) ∈ chosen)
    (u : Fin n) : degOf chosen u.val = G.degree u := by
  have hge : G.degree u ≤ degOf chosen u.val := by
    apply degree_le_degOf_of_cov G chosen u
    intro w huw
    rcases lt_trichotomy u.val w.val with hlt | heq | hgt
    · rw [min_eq_left (by omega), max_eq_right (by omega)]
      exact hcov u w hlt huw
    · exact absurd (Fin.ext heq) huw.ne
    · rw [min_eq_right (by omega), max_eq_left (by omega)]
      exact hcov w u hgt huw.symm
  have hle : degOf chosen u.val ≤ G.degree u := by
    have hnot : (min u.val u.val, max u.val u.val) ∉ chosen := by
      intro hm; have := (hord _ hm).1; omega
    have h1 := degOf_le_card_erase G chosen hnd hord hsub u u hnot
    have h2 : ((G.neighborFinset u).erase u).card ≤ (G.neighborFinset u).card := Finset.card_erase_le
    rw [G.card_neighborFinset_eq_degree] at h2
    exact h1.trans h2
  omega

private lemma checkEdges_sound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (g5 : Bool)
    (hg5 : g5 = true → G.CliqueFree 3 ∧
      ∀ a b c d : Fin n, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → False) :
    ∀ (rem chosen : List (ℕ × ℕ)),
      (∀ e ∈ chosen, e.1 < e.2 ∧ e.2 < n) →
      chosen.Nodup →
      (∀ e ∈ chosen, ∃ (hu : e.1 < n) (hv : e.2 < n), G.Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩) →
      (∀ e ∈ rem, e.1 < e.2 ∧ e.2 < n) →
      rem.Nodup →
      (∀ e ∈ rem, e ∉ chosen) →
      (∀ u v : Fin n, u.val < v.val → G.Adj u v → (u.val, v.val) ∈ chosen ∨ (u.val, v.val) ∈ rem) →
      checkEdges n g5 chosen rem = true →
      TaitColorable G
  | [], chosen, hord_c, hnd_c, hsub_c, _, _, _, hcov, hchk => by
    have hcov' : ∀ u v : Fin n, u.val < v.val → G.Adj u v → (u.val, v.val) ∈ chosen := by
      intro u v hlt huv
      rcases hcov u v hlt huv with h | h
      · exact h
      · cases h
    have hall3 : checkAllDeg3 n chosen = true := by
      dsimp only [checkAllDeg3]
      rw [List.all_eq_true]
      intro v hv
      have hvlt : v < n := List.mem_range.mp hv
      have hdv := degOf_eq_degree_of_exact G chosen hnd_c hord_c hsub_c hcov' ⟨v, hvlt⟩
      rw [hdeg] at hdv
      exact beq_iff_eq.mpr hdv
    dsimp only [checkEdges] at hchk
    rw [hall3, Bool.not_true, if_neg Bool.false_ne_true] at hchk
    cases hft : findTait chosen 0 with
    | none => rw [hft] at hchk; dsimp only at hchk; cases hchk
    | some sol =>
      rw [hft] at hchk
      dsimp only at hchk
      refine verifyTait_sound G chosen sol hnd_c ?_ hchk
      intro u v huv
      rcases lt_trichotomy u.val v.val with hlt | heq | hgt
      · rw [min_eq_left (by omega), max_eq_right (by omega)]
        exact hcov' u v hlt huv
      · exact absurd (Fin.ext heq) huv.ne
      · rw [min_eq_right (by omega), max_eq_left (by omega)]
        exact hcov' v u hgt huv.symm
  | (u, v) :: tail, chosen, hord_c, hnd_c, hsub_c, hord_r, hnd_r, hdisj, hcov, hchk => by
    have huv_ord : u < v ∧ v < n := hord_r (u, v) List.mem_cons_self
    obtain ⟨huv_not_tail, htail_nd⟩ := List.nodup_cons.mp hnd_r
    have huv_not_c : (u, v) ∉ chosen := hdisj (u, v) List.mem_cons_self
    dsimp only [checkEdges] at hchk
    have hsp := (Bool.and_eq_true _ _).mp hchk
    let fu : Fin n := ⟨u, by omega⟩
    let fv : Fin n := ⟨v, by omega⟩
    by_cases huv : G.Adj fu fv
    · have hadd := hsp.1
      have hdu : degOf chosen u < 3 := by
        have hnot : (min fu.val fv.val, max fu.val fv.val) ∉ chosen := by
          rw [show min fu.val fv.val = u by dsimp only [fu, fv]; omega,
              show max fu.val fv.val = v by dsimp only [fu, fv]; omega]
          exact huv_not_c
        have hle := degOf_le_card_erase G chosen hnd_c hord_c hsub_c fu fv hnot
        have hm : fv ∈ G.neighborFinset fu := (G.mem_neighborFinset fu fv).mpr huv
        rw [Finset.card_erase_of_mem hm, G.card_neighborFinset_eq_degree, hdeg fu] at hle
        exact Nat.lt_of_le_of_lt hle (by decide)
      have hdv : degOf chosen v < 3 := by
        have hnot : (min fv.val fu.val, max fv.val fu.val) ∉ chosen := by
          rw [show min fv.val fu.val = u by dsimp only [fu, fv]; omega,
              show max fv.val fu.val = v by dsimp only [fu, fv]; omega]
          exact huv_not_c
        have hle := degOf_le_card_erase G chosen hnd_c hord_c hsub_c fv fu hnot
        have hm : fu ∈ G.neighborFinset fv := (G.mem_neighborFinset fv fu).mpr huv.symm
        rw [Finset.card_erase_of_mem hm, G.card_neighborFinset_eq_degree, hdeg fv] at hle
        exact Nat.lt_of_le_of_lt hle (by decide)
      have hc34_ok : (!g5 || !hasC34 chosen u v) = true := by
        cases hg5v : g5 with
        | false => rfl
        | true =>
          obtain ⟨htri, hnoC4⟩ := hg5 hg5v
          simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true']
          cases hc34 : hasC34 chosen u v with
          | false => rfl
          | true =>
            exfalso
            dsimp only [hasC34] at hc34
            obtain ⟨w1, hw1_mem, hw1_ok⟩ := List.any_eq_true.mp hc34
            obtain ⟨w2, hw2_mem, hw2_ok⟩ := List.any_eq_true.mp hw1_ok
            obtain ⟨e1, he1_c, he1_eq⟩ := (mem_neighborsOf_iff chosen u w1).mp hw1_mem
            obtain ⟨e2, he2_c, he2_eq⟩ := (mem_neighborsOf_iff chosen v w2).mp hw2_mem
            have he1_lt : w1 < n := by
              have ho := hord_c e1 he1_c
              rcases he1_eq with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> omega
            have he2_lt : w2 < n := by
              have ho := hord_c e2 he2_c
              rcases he2_eq with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> omega
            let fw1 : Fin n := ⟨w1, he1_lt⟩
            let fw2 : Fin n := ⟨w2, he2_lt⟩
            have hadj_uw1 : G.Adj fu fw1 := by
              obtain ⟨ha, hb, hadj⟩ := hsub_c e1 he1_c
              rcases he1_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have hu' : fu = ⟨e1.1, ha⟩ := Fin.ext h1.symm
                have hw' : fw1 = ⟨e1.2, hb⟩ := Fin.ext h2.symm
                rw [hu', hw']; exact hadj
              · have hu' : fu = ⟨e1.2, hb⟩ := Fin.ext h2.symm
                have hw' : fw1 = ⟨e1.1, ha⟩ := Fin.ext h1.symm
                rw [hu', hw']; exact hadj.symm
            have hadj_vw2 : G.Adj fv fw2 := by
              obtain ⟨ha, hb, hadj⟩ := hsub_c e2 he2_c
              rcases he2_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have hv' : fv = ⟨e2.1, ha⟩ := Fin.ext h1.symm
                have hw' : fw2 = ⟨e2.2, hb⟩ := Fin.ext h2.symm
                rw [hv', hw']; exact hadj
              · have hv' : fv = ⟨e2.2, hb⟩ := Fin.ext h2.symm
                have hw' : fw2 = ⟨e2.1, ha⟩ := Fin.ext h1.symm
                rw [hv', hw']; exact hadj.symm
            rcases (Bool.or_eq_true _ _).mp hw2_ok with heqw | hedge
            · have h12 : fw1 = fw2 := Fin.ext (beq_iff_eq.mp heqw)
              rw [← h12] at hadj_vw2
              exact not_triangle htri huv hadj_uw1 hadj_vw2
            · obtain ⟨e3, he3_c, he3_eq⟩ := (hasEdge_iff chosen w1 w2).mp hedge
              have hadj_w1w2 : G.Adj fw1 fw2 := by
                obtain ⟨ha, hb, hadj⟩ := hsub_c e3 he3_c
                rcases he3_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · have h1' : fw1 = ⟨e3.1, ha⟩ := Fin.ext h1.symm
                  have h2' : fw2 = ⟨e3.2, hb⟩ := Fin.ext h2.symm
                  rw [h1', h2']; exact hadj
                · have h1' : fw1 = ⟨e3.2, hb⟩ := Fin.ext h2.symm
                  have h2' : fw2 = ⟨e3.1, ha⟩ := Fin.ext h1.symm
                  rw [h1', h2']; exact hadj.symm
              have hw1_ne_v : fw1 ≠ fv := by
                intro heq
                have hv1 : w1 = v := congrArg Fin.val heq
                apply huv_not_c
                have ho := hord_c e1 he1_c
                rcases he1_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · have : e1 = (u, v) := Prod.ext h1 (h2.trans hv1)
                  exact this ▸ he1_c
                · omega
              have hw2_ne_u : fw2 ≠ fu := by
                intro heq
                have hu2 : w2 = u := congrArg Fin.val heq
                apply huv_not_c
                have ho := hord_c e2 he2_c
                rcases he2_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · omega
                · have : e2 = (u, v) := Prod.ext (h1.trans hu2) h2
                  exact this ▸ he2_c
              exact hnoC4 fu fw1 fw2 fv hw2_ne_u.symm hw1_ne_v hadj_uw1 hadj_w1w2 hadj_vw2.symm huv.symm
      have hcond : (decide (degOf chosen u < 3) && decide (degOf chosen v < 3) && (!g5 || !hasC34 chosen u v)) = true := by
        rw [Bool.and_eq_true, Bool.and_eq_true]
        exact ⟨⟨decide_eq_true hdu, decide_eq_true hdv⟩, hc34_ok⟩
      rw [if_pos hcond] at hadd
      refine checkEdges_sound G hdeg g5 hg5 tail ((u, v) :: chosen) ?_ ?_ ?_ ?_ htail_nd ?_ ?_ hadd
      · intro e he
        rcases List.mem_cons.mp he with rfl | hmem
        · exact huv_ord
        · exact hord_c e hmem
      · exact List.nodup_cons.mpr ⟨huv_not_c, hnd_c⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | hmem
        · exact ⟨by omega, by omega, huv⟩
        · exact hsub_c e hmem
      · intro e he; exact hord_r e (List.mem_cons_of_mem _ he)
      · intro e he hmem
        rcases List.mem_cons.mp hmem with rfl | hmc
        · exact huv_not_tail he
        · exact hdisj e (List.mem_cons_of_mem _ he) hmc
      · intro a b hab_lt hab
        rcases hcov a b hab_lt hab with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · rcases List.mem_cons.mp h2 with heq | ht
          · exact Or.inl (heq ▸ List.mem_cons_self)
          · exact Or.inr ht
    · have hskip := hsp.2
      have hcov_skip : ∀ a b : Fin n, a.val < b.val → G.Adj a b →
          (a.val, b.val) ∈ chosen ∨ (a.val, b.val) ∈ tail := by
        intro a b hab_lt hab
        rcases hcov a b hab_lt hab with h1 | h2
        · exact Or.inl h1
        · rcases List.mem_cons.mp h2 with heq | ht
          · exfalso
            have ha : a = fu := Fin.ext (congrArg Prod.fst heq)
            have hb : b = fv := Fin.ext (congrArg Prod.snd heq)
            exact huv (ha ▸ hb ▸ hab)
          · exact Or.inr ht
      have hcov_pair : ∀ (x w : Fin n), G.Adj x w → (min x.val w.val, max x.val w.val) ∈ chosen ++ tail := by
        intro x w hxw
        rcases lt_trichotomy x.val w.val with hlt | heq | hgt
        · rw [min_eq_left (by omega), max_eq_right (by omega)]
          exact List.mem_append.mpr (hcov_skip x w hlt hxw)
        · exact absurd (Fin.ext heq) hxw.ne
        · rw [min_eq_right (by omega), max_eq_left (by omega)]
          exact List.mem_append.mpr (hcov_skip w x hgt hxw.symm)
      have hdu : 3 ≤ degOf chosen u + degOf tail u := by
        have h := degree_le_degOf_of_cov G (chosen ++ tail) fu (hcov_pair fu)
        rw [hdeg fu, degOf_append] at h
        exact h
      have hdv : 3 ≤ degOf chosen v + degOf tail v := by
        have h := degree_le_degOf_of_cov G (chosen ++ tail) fv (hcov_pair fv)
        rw [hdeg fv, degOf_append] at h
        exact h
      have hcond : (decide (3 ≤ degOf chosen u + degOf tail u) && decide (3 ≤ degOf chosen v + degOf tail v)) = true := by
        rw [Bool.and_eq_true]
        exact ⟨decide_eq_true hdu, decide_eq_true hdv⟩
      rw [if_pos hcond] at hskip
      refine checkEdges_sound G hdeg g5 hg5 tail chosen hord_c hnd_c hsub_c
        (fun e he => hord_r e (List.mem_cons_of_mem _ he)) htail_nd
        (fun e he => hdisj e (List.mem_cons_of_mem _ he)) hcov_skip hskip

-- Concrete edge lists & split decide+kernel chunks for Fin 6, Fin 8, and Fin 12 girth>=5

private def base6 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3)]
private def rem6 : List (ℕ × ℕ) :=
  [(1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]

private theorem chk_cubic6 : checkEdges 6 false base6 rem6 = true := by decide +kernel

private def base8 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3)]
private def rem8_t2 : List (ℕ × ℕ) :=
  [(1, 4), (1, 5), (1, 6), (1, 7),
   (2, 3), (2, 4), (2, 5), (2, 6), (2, 7),
   (3, 4), (3, 5), (3, 6), (3, 7),
   (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)]
private def rem8_t3 : List (ℕ × ℕ) :=
  [(1, 5), (1, 6), (1, 7),
   (2, 3), (2, 4), (2, 5), (2, 6), (2, 7),
   (3, 4), (3, 5), (3, 6), (3, 7),
   (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)]

private theorem chk_cubic8_ff0 : checkEdges 8 false base8 rem8_t3 = true := by decide +kernel
private theorem chk_cubic8_ff1 : checkEdges 8 false ((1, 4) :: base8) rem8_t3 = true := by decide +kernel
private theorem chk_cubic8_ft : checkEdges 8 false ((1, 3) :: base8) rem8_t2 = true := by decide +kernel
private theorem chk_cubic8_tf : checkEdges 8 false ((1, 2) :: base8) rem8_t2 = true := by decide +kernel
private theorem chk_cubic8_tt : checkEdges 8 false ((1, 3) :: (1, 2) :: base8) rem8_t2 = true := by decide +kernel

private def base12 : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8), (3, 9)]
private def rem12_t2 : List (ℕ × ℕ) :=
  [(4, 8), (4, 9), (4, 10), (4, 11),
   (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 11),
   (6, 8), (6, 9), (6, 10), (6, 11),
   (7, 8), (7, 9), (7, 10), (7, 11),
   (8, 10), (8, 11), (9, 10), (9, 11), (10, 11)]

private theorem chk_girth5_ff : checkEdges 12 true base12 rem12_t2 = true := by decide +kernel
private theorem chk_girth5_ft : checkEdges 12 true ((4, 7) :: base12) rem12_t2 = true := by decide +kernel
private theorem chk_girth5_tf : checkEdges 12 true ((4, 6) :: base12) rem12_t2 = true := by decide +kernel

private lemma cubic6_tait (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) : TaitColorable G := by
  have hcard0 : (G.neighborFinset 0).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdeg 0]
  obtain ⟨a, b, c, hab, hac, hbc, hN0⟩ := card_eq_three_ex hcard0
  have ha0 : G.Adj 0 a := (G.mem_neighborFinset 0 a).mp (by rw [hN0]; simp)
  have hb0 : G.Adj 0 b := (G.mem_neighborFinset 0 b).mp (by rw [hN0]; simp)
  have hc0 : G.Adj 0 c := (G.mem_neighborFinset 0 c).mp (by rw [hN0]; simp)
  have hnd : ([0, a, b, c] : List (Fin 6)).Nodup := by
    simp [ha0.ne, hb0.ne, hc0.ne, hab, hac, hbc]
  obtain ⟨e, he⟩ := exists_equiv_prefix [0, a, b, c] hnd
  apply tait_of_comap G e
  let G' := G.comap e
  have hdeg' : ∀ v, G'.degree v = 3 := fun v => (comap_degree G e v).trans (hdeg (e v))
  have he0 : e 0 = 0 := he 0 (by simp)
  have he1 : e 1 = a := he 1 (by simp)
  have he2 : e 2 = b := he 2 (by simp)
  have he3 : e 3 = c := he 3 (by simp)
  have hG0 : ∀ v : Fin 6, G'.Adj 0 v ↔ v = 1 ∨ v = 2 ∨ v = 3 := by
    intro v
    change G.Adj (e 0) (e v) ↔ _
    rw [he0, ← G.mem_neighborFinset, hN0]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [← he1, ← he2, ← he3]
    constructor
    · rintro (h | h | h)
      · exact Or.inl (e.injective h)
      · exact Or.inr (Or.inl (e.injective h))
      · exact Or.inr (Or.inr (e.injective h))
    · rintro (rfl | rfl | rfl) <;> simp
  refine checkEdges_sound G' hdeg' false (fun h => by cases h) rem6 base6
    (by decide) (by decide) ?_ (by decide) (by decide) (by decide) ?_ chk_cubic6
  · intro p hp
    simp only [base6, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by decide, by decide, (hG0 1).mpr (Or.inl rfl)⟩
    · exact ⟨by decide, by decide, (hG0 2).mpr (Or.inr (Or.inl rfl))⟩
    · exact ⟨by decide, by decide, (hG0 3).mpr (Or.inr (Or.inr rfl))⟩
  · intro u v hlt huv
    by_cases hu0 : u = 0
    · subst hu0
      rcases (hG0 v).mp huv with rfl | rfl | rfl <;> left <;> decide
    · right
      have h1 : 1 ≤ u.val := by
        cases u using Fin.cases with
        | zero => exact absurd rfl hu0
        | succ k => simp
      have hfin : ∀ x y : Fin 6, x.val < y.val → 1 ≤ x.val → (x.val, y.val) ∈ rem6 := by decide
      exact hfin u v hlt h1

private lemma cubic8_tait (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) : TaitColorable G := by
  have hcard0 : (G.neighborFinset 0).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdeg 0]
  obtain ⟨a, b, c, hab, hac, hbc, hN0⟩ := card_eq_three_ex hcard0
  have ha0 : G.Adj 0 a := (G.mem_neighborFinset 0 a).mp (by rw [hN0]; simp)
  have hb0 : G.Adj 0 b := (G.mem_neighborFinset 0 b).mp (by rw [hN0]; simp)
  have hc0 : G.Adj 0 c := (G.mem_neighborFinset 0 c).mp (by rw [hN0]; simp)
  have hnd : ([0, a, b, c] : List (Fin 8)).Nodup := by
    simp [ha0.ne, hb0.ne, hc0.ne, hab, hac, hbc]
  obtain ⟨e, he⟩ := exists_equiv_prefix [0, a, b, c] hnd
  apply tait_of_comap G e
  let G' := G.comap e
  have hdeg' : ∀ v, G'.degree v = 3 := fun v => (comap_degree G e v).trans (hdeg (e v))
  have he0 : e 0 = 0 := he 0 (by simp)
  have he1 : e 1 = a := he 1 (by simp)
  have he2 : e 2 = b := he 2 (by simp)
  have he3 : e 3 = c := he 3 (by simp)
  have hG0 : ∀ v : Fin 8, G'.Adj 0 v ↔ v = 1 ∨ v = 2 ∨ v = 3 := by
    intro v
    change G.Adj (e 0) (e v) ↔ _
    rw [he0, ← G.mem_neighborFinset, hN0]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rw [← he1, ← he2, ← he3]
    constructor
    · rintro (h | h | h)
      · exact Or.inl (e.injective h)
      · exact Or.inr (Or.inl (e.injective h))
      · exact Or.inr (Or.inr (e.injective h))
    · rintro (rfl | rfl | rfl) <;> simp
  have hbase_sub : ∀ p ∈ base8, ∃ (hu : p.1 < 8) (hv : p.2 < 8), G'.Adj ⟨p.1, hu⟩ ⟨p.2, hv⟩ := by
    intro p hp
    simp only [base8, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by decide, by decide, (hG0 1).mpr (Or.inl rfl)⟩
    · exact ⟨by decide, by decide, (hG0 2).mpr (Or.inr (Or.inl rfl))⟩
    · exact ⟨by decide, by decide, (hG0 3).mpr (Or.inr (Or.inr rfl))⟩
  have hcov_all : ∀ u v : Fin 8, u.val < v.val → G'.Adj u v →
      (u.val, v.val) ∈ base8 ∨ (u.val, v.val) = (1, 2) ∨ (u.val, v.val) = (1, 3) ∨
      (u.val, v.val) ∈ rem8_t2 := by
    intro u v hlt huv
    by_cases hu0 : u = 0
    · subst hu0
      rcases (hG0 v).mp huv with rfl | rfl | rfl <;> left <;> decide
    · right
      have h1 : 1 ≤ u.val := by
        cases u using Fin.cases with
        | zero => exact absurd rfl hu0
        | succ k => simp
      have hfin : ∀ x y : Fin 8, x.val < y.val → 1 ≤ x.val →
          (x.val, y.val) = (1, 2) ∨ (x.val, y.val) = (1, 3) ∨ (x.val, y.val) ∈ rem8_t2 := by decide
      exact hfin u v hlt h1
  by_cases h12 : G'.Adj 1 2
  · by_cases h13 : G'.Adj 1 3
    · refine checkEdges_sound G' hdeg' false (fun h => by cases h) rem8_t2 ((1, 3) :: (1, 2) :: base8)
        (by decide) (by decide) ?_ (by decide) (by decide) (by decide) ?_ chk_cubic8_tt
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp1
        · exact ⟨by decide, by decide, h13⟩
        · rcases List.mem_cons.mp hp1 with rfl | hp2
          · exact ⟨by decide, by decide, h12⟩
          · exact hbase_sub p hp2
      · intro u v hlt huv
        rcases hcov_all u v hlt huv with h | h | h | h
        · exact Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
        · exact Or.inl (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        · exact Or.inl (h ▸ List.mem_cons_self)
        · exact Or.inr h
    · refine checkEdges_sound G' hdeg' false (fun h => by cases h) rem8_t2 ((1, 2) :: base8)
        (by decide) (by decide) ?_ (by decide) (by decide) (by decide) ?_ chk_cubic8_tf
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp1
        · exact ⟨by decide, by decide, h12⟩
        · exact hbase_sub p hp1
      · intro u v hlt huv
        rcases hcov_all u v hlt huv with h | h | h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inl (h ▸ List.mem_cons_self)
        · exfalso
          have hu1 : u = 1 := Fin.ext (congrArg Prod.fst h)
          have hv3 : v = 3 := Fin.ext (congrArg Prod.snd h)
          exact h13 (hu1 ▸ hv3 ▸ huv)
        · exact Or.inr h
  · by_cases h13 : G'.Adj 1 3
    · refine checkEdges_sound G' hdeg' false (fun h => by cases h) rem8_t2 ((1, 3) :: base8)
        (by decide) (by decide) ?_ (by decide) (by decide) (by decide) ?_ chk_cubic8_ft
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp1
        · exact ⟨by decide, by decide, h13⟩
        · exact hbase_sub p hp1
      · intro u v hlt huv
        rcases hcov_all u v hlt huv with h | h | h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exfalso
          have hu1 : u = 1 := Fin.ext (congrArg Prod.fst h)
          have hv2 : v = 2 := Fin.ext (congrArg Prod.snd h)
          exact h12 (hu1 ▸ hv2 ▸ huv)
        · exact Or.inl (h ▸ List.mem_cons_self)
        · exact Or.inr h
    · by_cases h14 : G'.Adj 1 4
      · refine checkEdges_sound G' hdeg' false (fun h => by cases h) rem8_t3 ((1, 4) :: base8)
          (by decide) (by decide) ?_ (by decide) (by decide) (by decide) ?_ chk_cubic8_ff1
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp1
          · exact ⟨by decide, by decide, h14⟩
          · exact hbase_sub p hp1
        · intro u v hlt huv
          rcases hcov_all u v hlt huv with h | h | h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exfalso
            have hu1 : u = 1 := Fin.ext (congrArg Prod.fst h)
            have hv2 : v = 2 := Fin.ext (congrArg Prod.snd h)
            exact h12 (hu1 ▸ hv2 ▸ huv)
          · exfalso
            have hu1 : u = 1 := Fin.ext (congrArg Prod.fst h)
            have hv3 : v = 3 := Fin.ext (congrArg Prod.snd h)
            exact h13 (hu1 ▸ hv3 ▸ huv)
          · rcases List.mem_cons.mp h with heq | ht
            · exact Or.inl (heq ▸ List.mem_cons_self)
            · exact Or.inr ht
      · refine checkEdges_sound G' hdeg' false (fun h => by cases h) rem8_t3 base8
          (by decide) (by decide) hbase_sub (by decide) (by decide) (by decide) ?_ chk_cubic8_ff0
        intro u v hlt huv
        rcases hcov_all u v hlt huv with h | h | h | h
        · exact Or.inl h
        · exfalso
          have hu1 : u = 1 := Fin.ext (congrArg Prod.fst h)
          have hv2 : v = 2 := Fin.ext (congrArg Prod.snd h)
          exact h12 (hu1 ▸ hv2 ▸ huv)
        · exfalso
          have hu1 : u = 1 := Fin.ext (congrArg Prod.fst h)
          have hv3 : v = 3 := Fin.ext (congrArg Prod.snd h)
          exact h13 (hu1 ▸ hv3 ▸ huv)
        · rcases List.mem_cons.mp h with heq | ht
          · exfalso
            have hu1 : u = 1 := Fin.ext (congrArg Prod.fst heq)
            have hv4 : v = 4 := Fin.ext (congrArg Prod.snd heq)
            exact h14 (hu1 ▸ hv4 ▸ huv)
          · exact Or.inr ht

-- Girth >= 5 case on Fin 12

private lemma case_girth5 (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (htri : G.CliqueFree 3)
    (hnoC4 : ∀ a b c d : Fin 12, a ≠ c → b ≠ d →
      G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → False) :
    TaitColorable G := by
  have hcard0 : (G.neighborFinset 0).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdeg 0]
  obtain ⟨v1, v2, v3, h12, h13, h23, hN0⟩ := card_eq_three_ex hcard0
  have hv01 : G.Adj 0 v1 := (G.mem_neighborFinset 0 v1).mp (by rw [hN0]; simp)
  have hv02 : G.Adj 0 v2 := (G.mem_neighborFinset 0 v2).mp (by rw [hN0]; simp)
  have hv03 : G.Adj 0 v3 := (G.mem_neighborFinset 0 v3).mp (by rw [hN0]; simp)
  obtain ⟨v4, v5, h45, h40, h50, h14, h15, hN1⟩ := other_two_neighbors G hdeg hv01.symm
  obtain ⟨v6, v7, h67, h60, h70, h26, h27, hN2⟩ := other_two_neighbors G hdeg hv02.symm
  obtain ⟨v8, v9, h89, h80, h90, h38, h39, hN3⟩ := other_two_neighbors G hdeg hv03.symm
  have hdisj : ∀ {a b x : Fin 12}, G.Adj 0 a → G.Adj 0 b → a ≠ b → G.Adj a x → x ≠ 0 → ¬ G.Adj b x := by
    intro a b x ha hb hab hax hx0 hbx
    exact hnoC4 0 a x b hx0.symm hab ha hax hbx.symm hb.symm
  have hnot_nb : ∀ {a b x : Fin 12}, G.Adj 0 a → G.Adj 0 b → G.Adj a x → x ≠ b :=
    fun ha hb hax h => by subst h; exact not_triangle htri ha hb hax
  have hnd : ([0, v1, v2, v3, v4, v5, v6, v7, v8, v9] : List (Fin 12)).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true]
    refine ⟨⟨hv01.ne, hv02.ne, hv03.ne, h40.symm, h50.symm, h60.symm, h70.symm, h80.symm, h90.symm⟩,
      ⟨h12, h13, h14.ne, h15.ne, (hnot_nb hv02 hv01 h26).symm, (hnot_nb hv02 hv01 h27).symm,
        (hnot_nb hv03 hv01 h38).symm, (hnot_nb hv03 hv01 h39).symm⟩,
      ⟨h23, (hnot_nb hv01 hv02 h14).symm, (hnot_nb hv01 hv02 h15).symm, h26.ne, h27.ne,
        (hnot_nb hv03 hv02 h38).symm, (hnot_nb hv03 hv02 h39).symm⟩,
      ⟨(hnot_nb hv01 hv03 h14).symm, (hnot_nb hv01 hv03 h15).symm,
        (hnot_nb hv02 hv03 h26).symm, (hnot_nb hv02 hv03 h27).symm, h38.ne, h39.ne⟩,
      ⟨h45, fun h => hdisj hv01 hv02 h12 h14 h40 (h.symm ▸ h26),
        fun h => hdisj hv01 hv02 h12 h14 h40 (h.symm ▸ h27),
        fun h => hdisj hv01 hv03 h13 h14 h40 (h.symm ▸ h38),
        fun h => hdisj hv01 hv03 h13 h14 h40 (h.symm ▸ h39)⟩,
      ⟨fun h => hdisj hv01 hv02 h12 h15 h50 (h.symm ▸ h26),
        fun h => hdisj hv01 hv02 h12 h15 h50 (h.symm ▸ h27),
        fun h => hdisj hv01 hv03 h13 h15 h50 (h.symm ▸ h38),
        fun h => hdisj hv01 hv03 h13 h15 h50 (h.symm ▸ h39)⟩,
      ⟨h67, fun h => hdisj hv02 hv03 h23 h26 h60 (h.symm ▸ h38),
        fun h => hdisj hv02 hv03 h23 h26 h60 (h.symm ▸ h39)⟩,
      ⟨fun h => hdisj hv02 hv03 h23 h27 h70 (h.symm ▸ h38),
        fun h => hdisj hv02 hv03 h23 h27 h70 (h.symm ▸ h39)⟩,
      ⟨h89, not_false⟩⟩
  obtain ⟨e, he⟩ := exists_equiv_prefix [0, v1, v2, v3, v4, v5, v6, v7, v8, v9] hnd
  apply tait_of_comap G e
  let G' := G.comap e
  have hdeg' : ∀ v, G'.degree v = 3 := fun v => (comap_degree G e v).trans (hdeg (e v))
  have htri' : G'.CliqueFree 3 := comap_cliqueFree G e htri
  have hnoC4' : ∀ a b c d : Fin 12, a ≠ c → b ≠ d →
      G'.Adj a b → G'.Adj b c → G'.Adj c d → G'.Adj d a → False :=
    fun a b c d hac hbd hab hbc hcd hda =>
      hnoC4 (e a) (e b) (e c) (e d) (fun h => hac (e.injective h))
        (fun h => hbd (e.injective h)) hab hbc hcd hda
  have he0 : e 0 = 0 := he 0 (by simp)
  have he1 : e 1 = v1 := he 1 (by simp)
  have he2 : e 2 = v2 := he 2 (by simp)
  have he3 : e 3 = v3 := he 3 (by simp)
  have he4 : e 4 = v4 := he 4 (by simp)
  have he5 : e 5 = v5 := he 5 (by simp)
  have he6 : e 6 = v6 := he 6 (by simp)
  have he7 : e 7 = v7 := he 7 (by simp)
  have he8 : e 8 = v8 := he 8 (by simp)
  have he9 : e 9 = v9 := he 9 (by simp)
  have mk_nb : ∀ (u p q r : Fin 12)
      (hN : ∀ v, G.Adj (e u) v ↔ v = e p ∨ v = e q ∨ v = e r),
      ∀ v, G'.Adj u v ↔ v = p ∨ v = q ∨ v = r := by
    intro u p q r hN v
    change G.Adj (e u) (e v) ↔ _
    rw [hN (e v)]
    constructor
    · rintro (h | h | h)
      · exact Or.inl (e.injective h)
      · exact Or.inr (Or.inl (e.injective h))
      · exact Or.inr (Or.inr (e.injective h))
    · rintro (rfl | rfl | rfl) <;> simp
  have hG0 : ∀ v, G'.Adj 0 v ↔ v = 1 ∨ v = 2 ∨ v = 3 := mk_nb 0 1 2 3 fun v => by
    rw [he0, ← G.mem_neighborFinset, hN0, he1, he2, he3]; simp
  have hG1 : ∀ v, G'.Adj 1 v ↔ v = 0 ∨ v = 4 ∨ v = 5 := mk_nb 1 0 4 5 fun v => by
    rw [he1, he0, he4, he5]; exact hN1 v
  have hG2 : ∀ v, G'.Adj 2 v ↔ v = 0 ∨ v = 6 ∨ v = 7 := mk_nb 2 0 6 7 fun v => by
    rw [he2, he0, he6, he7]; exact hN2 v
  have hG3 : ∀ v, G'.Adj 3 v ↔ v = 0 ∨ v = 8 ∨ v = 9 := mk_nb 3 0 8 9 fun v => by
    rw [he3, he0, he8, he9]; exact hN3 v
  have hno45 : ¬ G'.Adj 4 5 := fun h =>
    not_triangle htri' ((hG1 4).mpr (Or.inr (Or.inl rfl))) ((hG1 5).mpr (Or.inr (Or.inr rfl))) h
  have hno67 : ¬ G'.Adj 6 7 := fun h =>
    not_triangle htri' ((hG2 6).mpr (Or.inr (Or.inl rfl))) ((hG2 7).mpr (Or.inr (Or.inr rfl))) h
  have hno89 : ¬ G'.Adj 8 9 := fun h =>
    not_triangle htri' ((hG3 8).mpr (Or.inr (Or.inl rfl))) ((hG3 9).mpr (Or.inr (Or.inr rfl))) h
  have hbase_sub : ∀ p ∈ base12, ∃ (hu : p.1 < 12) (hv : p.2 < 12), G'.Adj ⟨p.1, hu⟩ ⟨p.2, hv⟩ := by
    intro p hp
    simp only [base12, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by decide, (hG0 1).mpr (Or.inl rfl)⟩
    · exact ⟨by decide, by decide, (hG0 2).mpr (Or.inr (Or.inl rfl))⟩
    · exact ⟨by decide, by decide, (hG0 3).mpr (Or.inr (Or.inr rfl))⟩
    · exact ⟨by decide, by decide, (hG1 4).mpr (Or.inr (Or.inl rfl))⟩
    · exact ⟨by decide, by decide, (hG1 5).mpr (Or.inr (Or.inr rfl))⟩
    · exact ⟨by decide, by decide, (hG2 6).mpr (Or.inr (Or.inl rfl))⟩
    · exact ⟨by decide, by decide, (hG2 7).mpr (Or.inr (Or.inr rfl))⟩
    · exact ⟨by decide, by decide, (hG3 8).mpr (Or.inr (Or.inl rfl))⟩
    · exact ⟨by decide, by decide, (hG3 9).mpr (Or.inr (Or.inr rfl))⟩
  have hcov_all : ∀ u v : Fin 12, u.val < v.val → G'.Adj u v →
      (u.val, v.val) ∈ base12 ∨ (u.val, v.val) = (4, 6) ∨ (u.val, v.val) = (4, 7) ∨
      (u.val, v.val) ∈ rem12_t2 := by
    intro u v hlt huv
    by_cases hu0 : u = 0
    · subst hu0; rcases (hG0 v).mp huv with rfl | rfl | rfl <;> left <;> decide
    · by_cases hu1 : u = 1
      · subst hu1
        rcases (hG1 v).mp huv with rfl | rfl | rfl
        · exact absurd hlt (by decide)
        · left; decide
        · left; decide
      · by_cases hu2 : u = 2
        · subst hu2
          rcases (hG2 v).mp huv with rfl | rfl | rfl
          · exact absurd hlt (by decide)
          · left; decide
          · left; decide
        · by_cases hu3 : u = 3
          · subst hu3
            rcases (hG3 v).mp huv with rfl | rfl | rfl
            · exact absurd hlt (by decide)
            · left; decide
            · left; decide
          · by_cases hp45 : u = 4 ∧ v = 5
            · exact absurd (hp45.1 ▸ hp45.2 ▸ huv) hno45
            · by_cases hp67 : u = 6 ∧ v = 7
              · exact absurd (hp67.1 ▸ hp67.2 ▸ huv) hno67
              · by_cases hp89 : u = 8 ∧ v = 9
                · exact absurd (hp89.1 ▸ hp89.2 ▸ huv) hno89
                · right
                  have hfin : ∀ x y : Fin 12,
                      (decide (x.val < y.val) && decide (x ≠ 0) && decide (x ≠ 1) && decide (x ≠ 2) &&
                       decide (x ≠ 3) && !(decide (x = 4) && decide (y = 5)) &&
                       !(decide (x = 6) && decide (y = 7)) && !(decide (x = 8) && decide (y = 9))) = true →
                      ((x.val, y.val) == (4, 6) || (x.val, y.val) == (4, 7) || rem12_t2.contains (x.val, y.val)) = true := by
                    decide
                  have hcond : (decide (u.val < v.val) && decide (u ≠ 0) && decide (u ≠ 1) && decide (u ≠ 2) &&
                       decide (u ≠ 3) && !(decide (u = 4) && decide (v = 5)) &&
                       !(decide (u = 6) && decide (v = 7)) && !(decide (u = 8) && decide (v = 9))) = true := by
                    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
                      decide_eq_true_eq, decide_eq_false_iff_not]
                    refine ⟨⟨⟨⟨⟨⟨⟨hlt, hu0⟩, hu1⟩, hu2⟩, hu3⟩, ?_⟩, ?_⟩, ?_⟩
                    · by_cases h4 : u = 4
                      · exact Or.inr (fun h5 => hp45 ⟨h4, h5⟩)
                      · exact Or.inl h4
                    · by_cases h6 : u = 6
                      · exact Or.inr (fun h7 => hp67 ⟨h6, h7⟩)
                      · exact Or.inl h6
                    · by_cases h8 : u = 8
                      · exact Or.inr (fun h9 => hp89 ⟨h8, h9⟩)
                      · exact Or.inl h8
                  have hres := hfin u v hcond
                  rcases (Bool.or_eq_true _ _).mp hres with h12 | h3
                  · rcases (Bool.or_eq_true _ _).mp h12 with h1 | h2
                    · exact Or.inl (beq_iff_eq.mp h1)
                    · exact Or.inr (Or.inl (beq_iff_eq.mp h2))
                  · exact Or.inr (Or.inr (List.contains_iff_mem.mp h3))
  by_cases h46 : G'.Adj 4 6
  · have hno47 : ¬ G'.Adj 4 7 := fun h47 =>
      hnoC4' 4 6 2 7 (by decide) (by decide) h46 ((hG2 6).mpr (Or.inr (Or.inl rfl))).symm
        ((hG2 7).mpr (Or.inr (Or.inr rfl))) h47.symm
    refine checkEdges_sound G' hdeg' true (fun _ => ⟨htri', hnoC4'⟩) rem12_t2 ((4, 6) :: base12)
      (by decide) (by decide) ?_ (by decide) (by decide) (by decide) ?_ chk_girth5_tf
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp1
      · exact ⟨by decide, by decide, h46⟩
      · exact hbase_sub p hp1
    · intro u v hlt huv
      rcases hcov_all u v hlt huv with h | h | h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inl (h ▸ List.mem_cons_self)
      · exfalso
        have hu4 : u = 4 := Fin.ext (congrArg Prod.fst h)
        have hv7 : v = 7 := Fin.ext (congrArg Prod.snd h)
        exact hno47 (hu4 ▸ hv7 ▸ huv)
      · exact Or.inr h
  · by_cases h47 : G'.Adj 4 7
    · refine checkEdges_sound G' hdeg' true (fun _ => ⟨htri', hnoC4'⟩) rem12_t2 ((4, 7) :: base12)
        (by decide) (by decide) ?_ (by decide) (by decide) (by decide) ?_ chk_girth5_ft
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp1
        · exact ⟨by decide, by decide, h47⟩
        · exact hbase_sub p hp1
      · intro u v hlt huv
        rcases hcov_all u v hlt huv with h | h | h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exfalso
          have hu4 : u = 4 := Fin.ext (congrArg Prod.fst h)
          have hv6 : v = 6 := Fin.ext (congrArg Prod.snd h)
          exact h46 (hu4 ▸ hv6 ▸ huv)
        · exact Or.inl (h ▸ List.mem_cons_self)
        · exact Or.inr h
    · refine checkEdges_sound G' hdeg' true (fun _ => ⟨htri', hnoC4'⟩) rem12_t2 base12
        (by decide) (by decide) hbase_sub (by decide) (by decide) (by decide) ?_ chk_girth5_ff
      intro u v hlt huv
      rcases hcov_all u v hlt huv with h | h | h | h
      · exact Or.inl h
      · exfalso
        have hu4 : u = 4 := Fin.ext (congrArg Prod.fst h)
        have hv6 : v = 6 := Fin.ext (congrArg Prod.snd h)
        exact h46 (hu4 ▸ hv6 ▸ huv)
      · exfalso
        have hu4 : u = 4 := Fin.ext (congrArg Prod.fst h)
        have hv7 : v = 7 := Fin.ext (congrArg Prod.snd h)
        exact h47 (hu4 ▸ hv7 ▸ huv)
      · exact Or.inr h

-- Cut & Mantel obstructions for Fin 12

private lemma no_closed_proper_subset (G : SimpleGraph (Fin 12))
    (hconn : G.Connected) (R : Finset (Fin 12)) (hne : R.Nonempty) (hlt : R.card < 12) :
    ∃ u ∈ R, ∃ v ∉ R, G.Adj u v := by
  obtain ⟨u0, hu0⟩ := hne
  have hex_out : ∃ w0 : Fin 12, w0 ∉ R := by
    by_contra hall
    have hsub : Finset.univ ⊆ R := by
      intro x _
      by_contra hxn
      exact hall ⟨x, hxn⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨w0, hw0⟩ := hex_out
  obtain ⟨p⟩ := hconn.preconnected u0 w0
  have walk_cross : ∀ {a b : Fin 12} (q : G.Walk a b), a ∈ R → b ∉ R →
      ∃ u ∈ R, ∃ v ∉ R, G.Adj u v := by
    intro a b q
    induction q with
    | nil => intro ha hb; exact absurd ha hb
    | @cons x y z hxy rest ih =>
      intro hx hz
      by_cases hy : y ∈ R
      · exact ih hy hz
      · exact ⟨x, hx, y, hy, hxy⟩
  exact walk_cross p hu0 hw0

private lemma cut_sum_identity (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (R : Finset (Fin 12)) :
    (∑ v ∈ Rᶜ, (G.neighborFinset v ∩ Rᶜ).card) +
    (∑ w ∈ R, (G.neighborFinset w ∩ Rᶜ).card) = 3 * Rᶜ.card := by
  have hcross : ∑ v ∈ Rᶜ, (G.neighborFinset v ∩ R).card =
      ∑ w ∈ R, (G.neighborFinset w ∩ Rᶜ).card := by
    have h1 : ∀ v : Fin 12, (G.neighborFinset v ∩ R).card =
        ∑ w ∈ R, if G.Adj v w then 1 else 0 := by
      intro v
      rw [← Finset.card_filter]
      congr 1
      ext w
      simp [Finset.mem_inter, Finset.mem_filter, G.mem_neighborFinset, and_comm]
    have h2 : ∀ w : Fin 12, (G.neighborFinset w ∩ Rᶜ).card =
        ∑ v ∈ Rᶜ, if G.Adj w v then 1 else 0 := by
      intro w
      rw [← Finset.card_filter]
      congr 1
      ext v
      simp [Finset.mem_inter, Finset.mem_filter, G.mem_neighborFinset, and_comm]
    simp_rw [h1, h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
    simp [G.adj_comm]
  rw [← hcross, ← Finset.sum_add_distrib]
  have heach : ∀ v ∈ Rᶜ, (G.neighborFinset v ∩ Rᶜ).card + (G.neighborFinset v ∩ R).card = 3 := by
    intro v _
    have hdisj : Disjoint (G.neighborFinset v ∩ Rᶜ) (G.neighborFinset v ∩ R) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 =>
        (Finset.mem_compl.mp (Finset.mem_inter.mp hx1).2) (Finset.mem_inter.mp hx2).2
    have huniv : Rᶜ ∪ R = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true]
      by_cases hx : x ∈ R
      · exact Or.inr hx
      · exact Or.inl hx
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.inter_union_distrib_left,
      huniv, Finset.inter_univ, G.card_neighborFinset_eq_degree, hdeg v]
  rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma no_4set_ge_10 (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (htri : G.CliqueFree 3) (T : Finset (Fin 12)) (hcard : T.card = 4)
    (hsum : 10 ≤ ∑ v ∈ T, (G.neighborFinset v ∩ T).card) : False := by
  obtain ⟨x1, x2, x3, x4, h12, h13, h14, h23, h24, h34, hTeq⟩ := card_eq_four_ex hcard
  subst hTeq
  let T : Finset (Fin 12) := {x1, x2, x3, x4}
  have hTc : T.card = 4 := by
    simp only [T, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
      Finset.card_singleton, not_or, h12, h13, h14, h23, h24, h34, not_false_eq_true, and_self]
  have hle3 : ∀ v ∈ T, (G.neighborFinset v ∩ T).card ≤ 3 := by
    intro v hv
    have hsub : G.neighborFinset v ∩ T ⊆ T.erase v := fun w hw =>
      Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1).ne.symm,
        (Finset.mem_inter.mp hw).2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv, hTc] at hle
    exact hle
  have hfull : ∀ v ∈ T, (G.neighborFinset v ∩ T).card = 3 → ∀ w ∈ T, w ≠ v → G.Adj v w := by
    intro v hv hd3 w hw hwv
    have hsub : G.neighborFinset v ∩ T ⊆ T.erase v := fun z hz =>
      Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hz).1).ne.symm,
        (Finset.mem_inter.mp hz).2⟩
    have heq : G.neighborFinset v ∩ T = T.erase v := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_erase_of_mem hv, hTc, hd3])
    have hw_in : w ∈ G.neighborFinset v ∩ T := heq ▸ Finset.mem_erase.mpr ⟨hwv, hw⟩
    exact (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw_in).1
  have hpair : ∀ u ∈ T, ∀ v ∈ T, u ≠ v →
      (G.neighborFinset u ∩ T).card = 3 → (G.neighborFinset v ∩ T).card = 3 → False := by
    intro u hu v hv huv hdu hdv
    have hcard_rem : ((T.erase u).erase v).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩),
        Finset.card_erase_of_mem hu, hTc]
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < ((T.erase u).erase v).card)
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
    have hwT : w ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
    exact not_triangle htri (hfull u hu hdu v hv huv.symm)
      (hfull u hu hdu w hwT hwu) (hfull v hv hdv w hwT hwv)
  have hsum_exp : ∑ v ∈ T, (G.neighborFinset v ∩ T).card =
      (G.neighborFinset x1 ∩ T).card + (G.neighborFinset x2 ∩ T).card +
      (G.neighborFinset x3 ∩ T).card + (G.neighborFinset x4 ∩ T).card := by
    simp only [T, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, not_or,
      h12, h13, h14, h23, h24, h34, not_false_eq_true, and_self, Finset.sum_singleton]
    ring
  have hx1m : x1 ∈ T := by simp [T]
  have hx2m : x2 ∈ T := by simp [T]
  have hx3m : x3 ∈ T := by simp [T]
  have hx4m : x4 ∈ T := by simp [T]
  have d1 := hle3 x1 hx1m
  have d2 := hle3 x2 hx2m
  have d3 := hle3 x3 hx3m
  have d4 := hle3 x4 hx4m
  change 10 ≤ ∑ v ∈ T, (G.neighborFinset v ∩ T).card at hsum
  rw [hsum_exp] at hsum
  by_cases c1 : (G.neighborFinset x1 ∩ T).card = 3
  · by_cases c2 : (G.neighborFinset x2 ∩ T).card = 3
    · exact hpair x1 hx1m x2 hx2m h12 c1 c2
    · by_cases c3 : (G.neighborFinset x3 ∩ T).card = 3
      · exact hpair x1 hx1m x3 hx3m h13 c1 c3
      · by_cases c4 : (G.neighborFinset x4 ∩ T).card = 3
        · exact hpair x1 hx1m x4 hx4m h14 c1 c4
        · omega
  · by_cases c2 : (G.neighborFinset x2 ∩ T).card = 3
    · by_cases c3 : (G.neighborFinset x3 ∩ T).card = 3
      · exact hpair x2 hx2m x3 hx3m h23 c2 c3
      · by_cases c4 : (G.neighborFinset x4 ∩ T).card = 3
        · exact hpair x2 hx2m x4 hx4m h24 c2 c4
        · omega
    · by_cases c3 : (G.neighborFinset x3 ∩ T).card = 3
      · by_cases c4 : (G.neighborFinset x4 ∩ T).card = 3
        · exact hpair x3 hx3m x4 hx4m h34 c3 c4
        · omega
      · omega

private lemma no_5set_ge_14 (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (htri : G.CliqueFree 3)
    (T : Finset (Fin 12)) (hcard : T.card = 5)
    (hsum : 14 ≤ ∑ v ∈ T, (G.neighborFinset v ∩ T).card) : False := by
  have hle3 : ∀ v ∈ T, (G.neighborFinset v ∩ T).card ≤ 3 := fun v _ =>
    (Finset.card_le_card Finset.inter_subset_left).trans (by rw [G.card_neighborFinset_eq_degree, hdeg v])
  have hex3 : ∃ u ∈ T, (G.neighborFinset u ∩ T).card = 3 := by
    by_contra hno
    have hle2 : ∀ v ∈ T, (G.neighborFinset v ∩ T).card ≤ 2 := by
      intro v hv
      have h3 := hle3 v hv
      have hne : (G.neighborFinset v ∩ T).card ≠ 3 := fun h => hno ⟨v, hv, h⟩
      omega
    have hbound := Finset.sum_le_sum hle2
    rw [Finset.sum_const, hcard] at hbound
    simp only [smul_eq_mul] at hbound
    omega
  obtain ⟨u, huT, hdu⟩ := hex3
  have hNu_sub : G.neighborFinset u ⊆ T := by
    have heq : G.neighborFinset u ∩ T = G.neighborFinset u :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        (by rw [G.card_neighborFinset_eq_degree, hdeg u, hdu])
    intro x hx
    exact (Finset.mem_inter.mp (heq.symm ▸ hx)).2
  have hcardu : (G.neighborFinset u).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdeg u]
  obtain ⟨a, b, c, hab, hac, hbc, hNu⟩ := card_eq_three_ex hcardu
  have hua : G.Adj u a := (G.mem_neighborFinset u a).mp (by rw [hNu]; simp)
  have hub : G.Adj u b := (G.mem_neighborFinset u b).mp (by rw [hNu]; simp)
  have huc : G.Adj u c := (G.mem_neighborFinset u c).mp (by rw [hNu]; simp)
  have haT : a ∈ T := hNu_sub (by rw [hNu]; simp)
  have hbT : b ∈ T := hNu_sub (by rw [hNu]; simp)
  have hcT : c ∈ T := hNu_sub (by rw [hNu]; simp)
  let R1 := (((T.erase u).erase a).erase b).erase c
  have hR1_card : R1.card = 1 := by
    have ha1 : a ∈ T.erase u := Finset.mem_erase.mpr ⟨hua.ne.symm, haT⟩
    have hb1 : b ∈ (T.erase u).erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_erase.mpr ⟨hub.ne.symm, hbT⟩⟩
    have hc1 : c ∈ ((T.erase u).erase a).erase b :=
      Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_erase.mpr ⟨huc.ne.symm, hcT⟩⟩⟩
    dsimp only [R1]
    rw [Finset.card_erase_of_mem hc1, Finset.card_erase_of_mem hb1,
      Finset.card_erase_of_mem ha1, Finset.card_erase_of_mem huT, hcard]
  obtain ⟨z, hz_eq⟩ := card_eq_one_ex hR1_card
  have hz_mem : z ∈ R1 := by rw [hz_eq]; simp
  have hzc : z ≠ c := (Finset.mem_erase.mp hz_mem).1
  have hzb : z ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hz_mem).2).1
  have hza : z ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz_mem).2).2).1
  have hzu : z ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz_mem).2).2).2).1
  have hzT : z ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz_mem).2).2).2).2
  have hTeq : T = {u, a, b, c, z} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      by_cases h1 : x = u
      · exact Or.inl h1
      · by_cases h2 : x = a
        · exact Or.inr (Or.inl h2)
        · by_cases h3 : x = b
          · exact Or.inr (Or.inr (Or.inl h3))
          · by_cases h4 : x = c
            · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
            · have hxR : x ∈ R1 := Finset.mem_erase.mpr ⟨h4, Finset.mem_erase.mpr ⟨h3,
                Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hx⟩⟩⟩⟩
              rw [hz_eq] at hxR
              exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp hxR))))
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> assumption
  have hnb_le2 : ∀ x, (x = a ∨ x = b ∨ x = c) → (G.neighborFinset x ∩ T).card ≤ 2 := by
    intro x hx
    have hsub : G.neighborFinset x ∩ T ⊆ ({u, z} : Finset (Fin 12)) := by
      intro w hw
      have hxw : G.Adj x w := (G.mem_neighborFinset x w).mp (Finset.mem_inter.mp hw).1
      have hwT : w ∈ T := (Finset.mem_inter.mp hw).2
      rw [hTeq] at hwT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwT ⊢
      rcases hwT with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · rcases hx with rfl | rfl | rfl
        · exact absurd rfl hxw.ne
        · exact absurd hxw (fun h => not_triangle htri hub hua h)
        · exact absurd hxw (fun h => not_triangle htri huc hua h)
      · rcases hx with rfl | rfl | rfl
        · exact absurd hxw (fun h => not_triangle htri hua hub h)
        · exact absurd rfl hxw.ne
        · exact absurd hxw (fun h => not_triangle htri huc hub h)
      · rcases hx with rfl | rfl | rfl
        · exact absurd hxw (fun h => not_triangle htri hua huc h)
        · exact absurd hxw (fun h => not_triangle htri hub huc h)
        · exact absurd rfl hxw.ne
      · exact Or.inr rfl
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le u {z}).trans (by simp))
  have hsum_exp : ∑ v ∈ T, (G.neighborFinset v ∩ T).card =
      (G.neighborFinset u ∩ T).card + (G.neighborFinset a ∩ T).card +
      (G.neighborFinset b ∩ T).card + (G.neighborFinset c ∩ T).card +
      (G.neighborFinset z ∩ T).card := by
    rw [Finset.sum_congr hTeq (fun _ _ => rfl)]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, not_or,
      hua.ne, hub.ne, huc.ne, hzu.symm, hab, hac, hza.symm, hbc, hzb.symm, hzc.symm,
      not_false_eq_true, and_self, Finset.sum_singleton]
    ring
  have da := hnb_le2 a (Or.inl rfl)
  have db := hnb_le2 b (Or.inr (Or.inl rfl))
  have dc := hnb_le2 c (Or.inr (Or.inr rfl))
  have dz := hle3 z hzT
  rw [hsum_exp] at hsum
  omega

-- Three clean graph-surgery boundary-coloring providers (zero classical!)

private lemma contract3_colors {k : ℕ} (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hcubic : ∀ (H : SimpleGraph (Fin (k + 1))) [DecidableRel H.Adj],
      (∀ v, H.degree v = 3) → TaitColorable H)
    (S : Finset (Fin 12)) (hSc : Sᶜ.card = k)
    (p1 p2 p3 q1 q2 q3 : Fin 12)
    (hq1 : q1 ∉ S) (hq2 : q2 ∉ S) (hq3 : q3 ∉ S)
    (hq12 : q1 ≠ q2) (hq13 : q1 ≠ q3) (hq23 : q2 ≠ q3)
    (he1 : G.Adj p1 q1) (he2 : G.Adj p2 q2) (he3 : G.Adj p3 q3)
    (hp1 : p1 ∈ S) (hp2 : p2 ∈ S) (hp3 : p3 ∈ S)
    (hcut : ∀ u ∈ S, ∀ v ∉ S, G.Adj u v → (u = p1 ∧ v = q1) ∨ (u = p2 ∧ v = q2) ∨ (u = p3 ∧ v = q3)) :
    ∃ (col : Fin 12 → Fin 12 → Fin 3) (α β γ : Fin 3),
      α ≠ β ∧ α ≠ γ ∧ β ≠ γ ∧
      (∀ u v, col u v = col v u) ∧
      (∀ u ∉ S, ∀ v ∉ S, ∀ w ∉ S, G.Adj u v → G.Adj u w → v ≠ w → col u v ≠ col u w) ∧
      (∀ w ∉ S, G.Adj q1 w → col q1 w ≠ α) ∧
      (∀ w ∉ S, G.Adj q2 w → col q2 w ≠ β) ∧
      (∀ w ∉ S, G.Adj q3 w → col q3 w ≠ γ) := by
  let e : Fin k ≃ ↥(Sᶜ) := (Sᶜ.equivFinOfCardEq hSc).symm
  let isExit (x : Fin 12) : Prop := x = q1 ∨ x = q2 ∨ x = q3
  let adj' (u v : Fin (k + 1)) : Prop :=
    if hu : u.val < k then
      if hv : v.val < k then G.Adj (e ⟨u.val, hu⟩).1 (e ⟨v.val, hv⟩).1
      else isExit (e ⟨u.val, hu⟩).1
    else
      if hv : v.val < k then isExit (e ⟨v.val, hv⟩).1
      else False
  let : DecidableRel adj' := fun u v => by dsimp only [adj']; infer_instance
  let H : SimpleGraph (Fin (k + 1)) := {
    Adj := adj'
    symm := ⟨fun u v h => by
      dsimp only [adj'] at h ⊢
      by_cases hu : u.val < k <;> by_cases hv : v.val < k
      · rw [dif_pos hu, dif_pos hv] at h; rw [dif_pos hv, dif_pos hu]; exact h.symm
      · rw [dif_pos hu, dif_neg hv] at h; rw [dif_neg hv, dif_pos hu]; exact h
      · rw [dif_neg hu, dif_pos hv] at h; rw [dif_pos hv, dif_neg hu]; exact h
      · rw [dif_neg hu, dif_neg hv] at h; exact h.elim⟩
    loopless := ⟨fun u h => by
      dsimp only [adj'] at h
      by_cases hu : u.val < k
      · rw [dif_pos hu, dif_pos hu] at h; exact h.ne rfl
      · rw [dif_neg hu, dif_neg hu] at h; exact h⟩
  }
  let : DecidableRel H.Adj := fun u v => inferInstanceAs (Decidable (adj' u v))
  let wLast : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
  let toH (x : Fin 12) (hx : x ∉ S) : Fin (k + 1) :=
    ⟨(e.symm ⟨x, Finset.mem_compl.mpr hx⟩).val, Nat.lt_succ_of_lt (e.symm ⟨x, Finset.mem_compl.mpr hx⟩).isLt⟩
  have htoH_lt : ∀ x hx, (toH x hx).val < k := fun x hx => (e.symm ⟨x, Finset.mem_compl.mpr hx⟩).isLt
  have htoH_e : ∀ x hx, (e ⟨(toH x hx).val, htoH_lt x hx⟩).1 = x := by
    intro x hx
    have h1 : (⟨(toH x hx).val, htoH_lt x hx⟩ : Fin k) = e.symm ⟨x, Finset.mem_compl.mpr hx⟩ :=
      Fin.ext rfl
    rw [h1, e.apply_symm_apply]
  have htoH_inj : ∀ x hx y hy, toH x hx = toH y hy → x = y := by
    intro x hx y hy h
    have h1 : (⟨(toH x hx).val, htoH_lt x hx⟩ : Fin k) = ⟨(toH y hy).val, htoH_lt y hy⟩ :=
      Fin.ext (congrArg (fun t : Fin (k + 1) => t.val) h)
    have h2 := congrArg (fun t : Fin k => (e t).1) h1
    rwa [htoH_e x hx, htoH_e y hy] at h2
  have hH_deg : ∀ u : Fin (k + 1), H.degree u = 3 := by
    intro u
    rw [← H.card_neighborFinset_eq_degree]
    by_cases hu : u.val < k
    · let x := (e ⟨u.val, hu⟩).1
      have hx : x ∉ S := Finset.mem_compl.mp (e ⟨u.val, hu⟩).2
      have hnb_out : ∀ y ∈ G.neighborFinset x, ∀ (hyS : y ∉ S), toH y hyS ∈ H.neighborFinset u := by
        intro y hy hyS
        rw [H.mem_neighborFinset]
        change adj' u (toH y hyS)
        dsimp only [adj']
        rw [dif_pos hu, dif_pos (htoH_lt y hyS), htoH_e y hyS]
        exact (G.mem_neighborFinset x y).mp hy
      by_cases hex : isExit x
      · have hex_one : ∃ p ∈ S, G.Adj p x ∧ ∀ z ∈ G.neighborFinset x, z ∈ S ↔ z = p := by
          rcases hex with hx1 | hx2 | hx3
          · refine ⟨p1, hp1, hx1.symm ▸ he1, fun z hz => ⟨fun hzS => ?_, fun h => h ▸ hp1⟩⟩
            have hzx : G.Adj z q1 := hx1 ▸ ((G.mem_neighborFinset x z).mp hz).symm
            rcases hcut z hzS q1 hq1 hzx with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h3⟩
            · exact h1
            · exact absurd h2 hq12
            · exact absurd h3 hq13
          · refine ⟨p2, hp2, hx2.symm ▸ he2, fun z hz => ⟨fun hzS => ?_, fun h => h ▸ hp2⟩⟩
            have hzx : G.Adj z q2 := hx2 ▸ ((G.mem_neighborFinset x z).mp hz).symm
            rcases hcut z hzS q2 hq2 hzx with ⟨_, h1⟩ | ⟨h2, _⟩ | ⟨_, h3⟩
            · exact absurd h1.symm hq12
            · exact h2
            · exact absurd h3 hq23
          · refine ⟨p3, hp3, hx3.symm ▸ he3, fun z hz => ⟨fun hzS => ?_, fun h => h ▸ hp3⟩⟩
            have hzx : G.Adj z q3 := hx3 ▸ ((G.mem_neighborFinset x z).mp hz).symm
            rcases hcut z hzS q3 hq3 hzx with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨h3, _⟩
            · exact absurd h1.symm hq13
            · exact absurd h2.symm hq23
            · exact h3
        obtain ⟨p, hpS, hpx, huniq⟩ := hex_one
        have hw_mem : wLast ∈ H.neighborFinset u := by
          rw [H.mem_neighborFinset]; change adj' u wLast
          dsimp only [adj']; rw [dif_pos hu, dif_neg (by dsimp only [wLast]; omega)]; exact hex
        have herase_card : ((G.neighborFinset x).erase p).card = 2 := by
          rw [Finset.card_erase_of_mem ((G.mem_neighborFinset x p).mpr hpx.symm),
            G.card_neighborFinset_eq_degree, hdeg x]
        have hbij : ((H.neighborFinset u).erase wLast).card = ((G.neighborFinset x).erase p).card := by
          refine Finset.card_bij (fun v hv =>
            have hvlt : v.val < k := by
              have hne : v ≠ wLast := (Finset.mem_erase.mp hv).1
              have hv_val : v.val ≠ k := fun h => hne (Fin.ext h)
              have hv_lt := v.isLt
              omega
            (e ⟨v.val, hvlt⟩).1) ?_ ?_ ?_
          · intro v hv
            have hne : v ≠ wLast := (Finset.mem_erase.mp hv).1
            have hvlt : v.val < k := by have : v.val ≠ k := fun h => hne (Fin.ext h); have := v.isLt; omega
            have hadj : H.Adj u v := (H.mem_neighborFinset u v).mp (Finset.mem_erase.mp hv).2
            change adj' u v at hadj
            dsimp only [adj'] at hadj
            rw [dif_pos hu, dif_pos hvlt] at hadj
            have hyS : (e ⟨v.val, hvlt⟩).1 ∉ S := Finset.mem_compl.mp (e ⟨v.val, hvlt⟩).2
            exact Finset.mem_erase.mpr ⟨fun heq => hyS (heq ▸ hpS), (G.mem_neighborFinset x _).mpr hadj⟩
          · intro v1 hv1 v2 hv2 heq
            have hv1lt : v1.val < k := by have hne := (Finset.mem_erase.mp hv1).1; have : v1.val ≠ k := fun h => hne (Fin.ext h); have := v1.isLt; omega
            have hv2lt : v2.val < k := by have hne := (Finset.mem_erase.mp hv2).1; have : v2.val ≠ k := fun h => hne (Fin.ext h); have := v2.isLt; omega
            have hsub : e ⟨v1.val, hv1lt⟩ = e ⟨v2.val, hv2lt⟩ := Subtype.ext heq
            exact Fin.ext (congrArg (fun t : Fin k => t.val) (e.injective hsub))
          · intro y hy
            have hyp : y ≠ p := (Finset.mem_erase.mp hy).1
            have hyN : y ∈ G.neighborFinset x := (Finset.mem_erase.mp hy).2
            have hyS : y ∉ S := fun h => hyp ((huniq y hyN).mp h)
            refine ⟨toH y hyS, Finset.mem_erase.mpr ⟨fun h => by
              have hlt := htoH_lt y hyS; have := congrArg Fin.val h; dsimp only [wLast] at this; omega,
              hnb_out y hyN hyS⟩, ?_⟩
            exact htoH_e y hyS
        rw [Finset.card_erase_of_mem hw_mem, herase_card] at hbij
        omega
      · have hnoS : ∀ y ∈ G.neighborFinset x, y ∉ S := by
          intro y hy hyS
          rcases hcut y hyS x hx ((G.mem_neighborFinset x y).mp hy).symm with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩
          · exact hex (Or.inl h1)
          · exact hex (Or.inr (Or.inl h2))
          · exact hex (Or.inr (Or.inr h3))
        have hbij : (H.neighborFinset u).card = (G.neighborFinset x).card := by
          refine Finset.card_bij (fun v hv =>
            have hvlt : v.val < k := by
              by_contra hge
              have hadj : H.Adj u v := (H.mem_neighborFinset u v).mp hv
              change adj' u v at hadj
              dsimp only [adj'] at hadj
              rw [dif_pos hu, dif_neg hge] at hadj
              exact hex hadj
            (e ⟨v.val, hvlt⟩).1) ?_ ?_ ?_
          · intro v hv
            have hvlt : v.val < k := by
              by_contra hge
              have hadj : H.Adj u v := (H.mem_neighborFinset u v).mp hv
              change adj' u v at hadj; dsimp only [adj'] at hadj; rw [dif_pos hu, dif_neg hge] at hadj
              exact hex hadj
            have hadj : H.Adj u v := (H.mem_neighborFinset u v).mp hv
            change adj' u v at hadj; dsimp only [adj'] at hadj; rw [dif_pos hu, dif_pos hvlt] at hadj
            exact (G.mem_neighborFinset x _).mpr hadj
          · intro v1 hv1 v2 hv2 heq
            have hv1lt : v1.val < k := by
              by_contra hge
              have hadj : H.Adj u v1 := (H.mem_neighborFinset u v1).mp hv1
              change adj' u v1 at hadj; dsimp only [adj'] at hadj; rw [dif_pos hu, dif_neg hge] at hadj
              exact hex hadj
            have hv2lt : v2.val < k := by
              by_contra hge
              have hadj : H.Adj u v2 := (H.mem_neighborFinset u v2).mp hv2
              change adj' u v2 at hadj; dsimp only [adj'] at hadj; rw [dif_pos hu, dif_neg hge] at hadj
              exact hex hadj
            exact Fin.ext (congrArg (fun t : Fin k => t.val) (e.injective (Subtype.ext heq)))
          · intro y hy
            have hyS := hnoS y hy
            exact ⟨toH y hyS, hnb_out y hy hyS, htoH_e y hyS⟩
        rw [hbij, G.card_neighborFinset_eq_degree, hdeg x]
    · have hNw : H.neighborFinset u = {toH q1 hq1, toH q2 hq2, toH q3 hq3} := by
        ext v
        simp only [H.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        change adj' u v ↔ _
        dsimp only [adj']
        rw [dif_neg hu]
        by_cases hv : v.val < k
        · rw [dif_pos hv]; dsimp only [isExit]
          have hv_eq : ∀ q hq, (e ⟨v.val, hv⟩).1 = q → v = toH q hq := fun q hq h =>
            Fin.ext (by
              have h1 : (⟨v.val, hv⟩ : Fin k) = e.symm ⟨q, Finset.mem_compl.mpr hq⟩ :=
                (e.symm_apply_apply _).symm.trans (congrArg e.symm (Subtype.ext h))
              exact congrArg (fun t : Fin k => t.val) h1)
          constructor
          · rintro (h | h | h)
            · exact Or.inl (hv_eq q1 hq1 h)
            · exact Or.inr (Or.inl (hv_eq q2 hq2 h))
            · exact Or.inr (Or.inr (hv_eq q3 hq3 h))
          · rintro (rfl | rfl | rfl)
            · exact Or.inl (htoH_e q1 hq1)
            · exact Or.inr (Or.inl (htoH_e q2 hq2))
            · exact Or.inr (Or.inr (htoH_e q3 hq3))
        · rw [dif_neg hv]
          constructor
          · intro h; cases h
          · rintro (rfl | rfl | rfl)
            · exact hv (htoH_lt q1 hq1)
            · exact hv (htoH_lt q2 hq2)
            · exact hv (htoH_lt q3 hq3)
      rw [hNw]
      have hne12 : toH q1 hq1 ≠ toH q2 hq2 := fun h => hq12 (htoH_inj q1 hq1 q2 hq2 h)
      have hne13 : toH q1 hq1 ≠ toH q3 hq3 := fun h => hq13 (htoH_inj q1 hq1 q3 hq3 h)
      have hne23 : toH q2 hq2 ≠ toH q3 hq3 := fun h => hq23 (htoH_inj q2 hq2 q3 hq3 h)
      simp [hne12, hne13, hne23]
  obtain ⟨colH, hcolH_sym, hcolH_inj⟩ := sym_col_of_tait H (hcubic H hH_deg)
  let colOut (u v : Fin 12) : Fin 3 :=
    if hu : u ∉ S then
      if hv : v ∉ S then colH (toH u hu) (toH v hv) else 0
    else 0
  have hadj_w : ∀ (q : Fin 12) (hq : q ∉ S), isExit q → H.Adj wLast (toH q hq) := by
    intro q hq hex
    change adj' wLast (toH q hq)
    dsimp only [adj']
    rw [dif_neg (by dsimp only [wLast]; omega), dif_pos (htoH_lt q hq), htoH_e q hq]
    exact hex
  have hadj_out : ∀ (u : Fin 12) (hu : u ∉ S) (v : Fin 12) (hv : v ∉ S),
      G.Adj u v → H.Adj (toH u hu) (toH v hv) := by
    intro u hu v hv huv
    change adj' (toH u hu) (toH v hv)
    dsimp only [adj']
    rw [dif_pos (htoH_lt u hu), dif_pos (htoH_lt v hv), htoH_e u hu, htoH_e v hv]
    exact huv
  have hne12 : toH q1 hq1 ≠ toH q2 hq2 := fun h => hq12 (htoH_inj q1 hq1 q2 hq2 h)
  have hne13 : toH q1 hq1 ≠ toH q3 hq3 := fun h => hq13 (htoH_inj q1 hq1 q3 hq3 h)
  have hne23 : toH q2 hq2 ≠ toH q3 hq3 := fun h => hq23 (htoH_inj q2 hq2 q3 hq3 h)
  refine ⟨colOut, colH wLast (toH q1 hq1), colH wLast (toH q2 hq2), colH wLast (toH q3 hq3),
    hcolH_inj wLast _ _ (hadj_w q1 hq1 (Or.inl rfl)) (hadj_w q2 hq2 (Or.inr (Or.inl rfl))) hne12,
    hcolH_inj wLast _ _ (hadj_w q1 hq1 (Or.inl rfl)) (hadj_w q3 hq3 (Or.inr (Or.inr rfl))) hne13,
    hcolH_inj wLast _ _ (hadj_w q2 hq2 (Or.inr (Or.inl rfl))) (hadj_w q3 hq3 (Or.inr (Or.inr rfl))) hne23,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    dsimp only [colOut]
    by_cases hu : u ∉ S <;> by_cases hv : v ∉ S
    · rw [dif_pos hu, dif_pos hv, dif_pos hv, dif_pos hu]; exact hcolH_sym _ _
    · rw [dif_pos hu, dif_neg hv, dif_neg hv]
    · rw [dif_neg hu, dif_pos hv, dif_neg hu]
    · rw [dif_neg hu, dif_neg hv]
  · intro u hu v hv w hw huv huw hvw
    dsimp only [colOut]
    rw [dif_pos hu, dif_pos hv, dif_pos hu, dif_pos hw]
    exact hcolH_inj (toH u hu) (toH v hv) (toH w hw)
      (hadj_out u hu v hv huv) (hadj_out u hu w hw huw) (fun h => hvw (htoH_inj v hv w hw h))
  · intro w hw hqw
    dsimp only [colOut]
    rw [dif_pos hq1, dif_pos hw, hcolH_sym wLast]
    exact hcolH_inj (toH q1 hq1) (toH w hw) wLast
      (hadj_out q1 hq1 w hw hqw) (hadj_w q1 hq1 (Or.inl rfl)).symm
      (fun h => by have := htoH_lt w hw; have := congrArg Fin.val h; dsimp only [wLast] at this; omega)
  · intro w hw hqw
    dsimp only [colOut]
    rw [dif_pos hq2, dif_pos hw, hcolH_sym wLast]
    exact hcolH_inj (toH q2 hq2) (toH w hw) wLast
      (hadj_out q2 hq2 w hw hqw) (hadj_w q2 hq2 (Or.inr (Or.inl rfl))).symm
      (fun h => by have := htoH_lt w hw; have := congrArg Fin.val h; dsimp only [wLast] at this; omega)
  · intro w hw hqw
    dsimp only [colOut]
    rw [dif_pos hq3, dif_pos hw, hcolH_sym wLast]
    exact hcolH_inj (toH q3 hq3) (toH w hw) wLast
      (hadj_out q3 hq3 w hw hqw) (hadj_w q3 hq3 (Or.inr (Or.inr rfl))).symm
      (fun h => by have := htoH_lt w hw; have := congrArg Fin.val h; dsimp only [wLast] at this; omega)

private lemma delete_add1_colors (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (S : Finset (Fin 12)) (hSc : Sᶜ.card = 6)
    (p1 p2 q1 q2 : Fin 12) (hp1 : p1 ∈ S) (hp2 : p2 ∈ S)
    (hq1 : q1 ∉ S) (hq2 : q2 ∉ S) (hq12 : q1 ≠ q2) (hnoq : ¬ G.Adj q1 q2)
    (he1 : G.Adj p1 q1) (he2 : G.Adj p2 q2)
    (hcut : ∀ u ∈ S, ∀ v ∉ S, G.Adj u v → (u = p1 ∧ v = q1) ∨ (u = p2 ∧ v = q2)) :
    ∃ (col : Fin 12 → Fin 12 → Fin 3) (α : Fin 3),
      (∀ u v, col u v = col v u) ∧
      (∀ u ∉ S, ∀ v ∉ S, ∀ w ∉ S, G.Adj u v → G.Adj u w → v ≠ w → col u v ≠ col u w) ∧
      (∀ w ∉ S, G.Adj q1 w → col q1 w ≠ α) ∧
      (∀ w ∉ S, G.Adj q2 w → col q2 w ≠ α) := by
  let e : Fin 6 ≃ ↥(Sᶜ) := (Sᶜ.equivFinOfCardEq hSc).symm
  let adj' (u v : Fin 6) : Prop :=
    G.Adj (e u).1 (e v).1 ∨ ((e u).1 = q1 ∧ (e v).1 = q2) ∨ ((e u).1 = q2 ∧ (e v).1 = q1)
  let : DecidableRel adj' := fun u v => by dsimp only [adj']; infer_instance
  let H : SimpleGraph (Fin 6) := {
    Adj := adj'
    symm := ⟨fun u v h => by
      rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
      · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
    loopless := ⟨fun u h => by
      rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h.ne rfl
      · exact hq12 (h1.symm.trans h2)
      · exact hq12 (h2.symm.trans h1)⟩
  }
  let : DecidableRel H.Adj := fun u v => inferInstanceAs (Decidable (adj' u v))
  let toH (x : Fin 12) (hx : x ∉ S) : Fin 6 := e.symm ⟨x, Finset.mem_compl.mpr hx⟩
  have htoH_e : ∀ x hx, (e (toH x hx)).1 = x := fun x hx => by
    dsimp only [toH]; rw [e.apply_symm_apply]
  have htoH_inj : ∀ x hx y hy, toH x hx = toH y hy → x = y := fun x hx y hy h => by
    have h1 := congrArg (fun t : Fin 6 => (e t).1) h
    rwa [htoH_e x hx, htoH_e y hy] at h1
  have hH_deg : ∀ u : Fin 6, H.degree u = 3 := by
    intro u
    rw [← H.card_neighborFinset_eq_degree]
    let x := (e u).1
    have hx : x ∉ S := Finset.mem_compl.mp (e u).2
    by_cases hxq1 : x = q1
    · have hq2_mem : toH q2 hq2 ∈ H.neighborFinset u := by
        rw [H.mem_neighborFinset]; exact Or.inr (Or.inl ⟨hxq1, htoH_e q2 hq2⟩)
      have herase : ((G.neighborFinset x).erase p1).card = 2 := by
        rw [Finset.card_erase_of_mem ((G.mem_neighborFinset x p1).mpr (hxq1 ▸ he1.symm)),
          G.card_neighborFinset_eq_degree, hdeg x]
      have hbij : ((H.neighborFinset u).erase (toH q2 hq2)).card = ((G.neighborFinset x).erase p1).card := by
        refine Finset.card_bij (fun v _ => (e v).1) ?_ ?_ ?_
        · intro v hv
          have hne : v ≠ toH q2 hq2 := (Finset.mem_erase.mp hv).1
          have hadj : H.Adj u v := (H.mem_neighborFinset u v).mp (Finset.mem_erase.mp hv).2
          have hvq2 : (e v).1 ≠ q2 := fun h => hne (e.injective (Subtype.ext (h.trans (htoH_e q2 hq2).symm)))
          have hGv : G.Adj x (e v).1 := by
            rcases hadj with h | ⟨_, h2⟩ | ⟨h1, _⟩
            · exact h
            · exact absurd h2 hvq2
            · exact absurd (hxq1.symm.trans h1) hq12
          have hvS : (e v).1 ∉ S := Finset.mem_compl.mp (e v).2
          exact Finset.mem_erase.mpr ⟨fun h => hvS (h ▸ hp1), (G.mem_neighborFinset x _).mpr hGv⟩
        · intro v1 _ v2 _ h; exact e.injective (Subtype.ext h)
        · intro y hy
          have hyp : y ≠ p1 := (Finset.mem_erase.mp hy).1
          have hyN : y ∈ G.neighborFinset x := (Finset.mem_erase.mp hy).2
          have hyS : y ∉ S := fun h => by
            rcases hcut y h q1 hq1 (hxq1 ▸ ((G.mem_neighborFinset x y).mp hyN).symm) with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hyp h1
            · exact hq12 h2
          refine ⟨toH y hyS, Finset.mem_erase.mpr ⟨fun h => ?_, (H.mem_neighborFinset u _).mpr
            (Or.inl (by rw [htoH_e y hyS]; exact (G.mem_neighborFinset x y).mp hyN))⟩, htoH_e y hyS⟩
          have hyq2 : y = q2 := htoH_inj y hyS q2 hq2 h
          exact hnoq (hxq1 ▸ hyq2 ▸ (G.mem_neighborFinset x y).mp hyN)
      rw [Finset.card_erase_of_mem hq2_mem, herase] at hbij
      omega
    · by_cases hxq2 : x = q2
      · have hq1_mem : toH q1 hq1 ∈ H.neighborFinset u := by
          rw [H.mem_neighborFinset]; exact Or.inr (Or.inr ⟨hxq2, htoH_e q1 hq1⟩)
        have herase : ((G.neighborFinset x).erase p2).card = 2 := by
          rw [Finset.card_erase_of_mem ((G.mem_neighborFinset x p2).mpr (hxq2 ▸ he2.symm)),
            G.card_neighborFinset_eq_degree, hdeg x]
        have hbij : ((H.neighborFinset u).erase (toH q1 hq1)).card = ((G.neighborFinset x).erase p2).card := by
          refine Finset.card_bij (fun v _ => (e v).1) ?_ ?_ ?_
          · intro v hv
            have hne : v ≠ toH q1 hq1 := (Finset.mem_erase.mp hv).1
            have hadj : H.Adj u v := (H.mem_neighborFinset u v).mp (Finset.mem_erase.mp hv).2
            have hvq1 : (e v).1 ≠ q1 := fun h => hne (e.injective (Subtype.ext (h.trans (htoH_e q1 hq1).symm)))
            have hGv : G.Adj x (e v).1 := by
              rcases hadj with h | ⟨h1, _⟩ | ⟨_, h2⟩
              · exact h
              · exact absurd (hxq2.symm.trans h1) hq12.symm
              · exact absurd h2 hvq1
            have hvS : (e v).1 ∉ S := Finset.mem_compl.mp (e v).2
            exact Finset.mem_erase.mpr ⟨fun h => hvS (h ▸ hp2), (G.mem_neighborFinset x _).mpr hGv⟩
          · intro v1 _ v2 _ h; exact e.injective (Subtype.ext h)
          · intro y hy
            have hyp : y ≠ p2 := (Finset.mem_erase.mp hy).1
            have hyN : y ∈ G.neighborFinset x := (Finset.mem_erase.mp hy).2
            have hyS : y ∉ S := fun h => by
              rcases hcut y h q2 hq2 (hxq2 ▸ ((G.mem_neighborFinset x y).mp hyN).symm) with ⟨_, h1⟩ | ⟨h2, _⟩
              · exact hq12 h1.symm
              · exact hyp h2
            refine ⟨toH y hyS, Finset.mem_erase.mpr ⟨fun h => ?_, (H.mem_neighborFinset u _).mpr
              (Or.inl (by rw [htoH_e y hyS]; exact (G.mem_neighborFinset x y).mp hyN))⟩, htoH_e y hyS⟩
            have hyq1 : y = q1 := htoH_inj y hyS q1 hq1 h
            exact hnoq (hxq2 ▸ hyq1 ▸ ((G.mem_neighborFinset x y).mp hyN).symm)
        rw [Finset.card_erase_of_mem hq1_mem, herase] at hbij
        omega
      · have hbij : (H.neighborFinset u).card = (G.neighborFinset x).card := by
          refine Finset.card_bij (fun v _ => (e v).1) ?_ ?_ ?_
          · intro v hv
            rcases (H.mem_neighborFinset u v).mp hv with h | ⟨h1, _⟩ | ⟨h1, _⟩
            · exact (G.mem_neighborFinset x _).mpr h
            · exact absurd h1 hxq1
            · exact absurd h1 hxq2
          · intro v1 _ v2 _ h; exact e.injective (Subtype.ext h)
          · intro y hy
            have hyS : y ∉ S := fun h => by
              rcases hcut y h x hx ((G.mem_neighborFinset x y).mp hy).symm with ⟨_, h1⟩ | ⟨_, h2⟩
              · exact hxq1 h1
              · exact hxq2 h2
            exact ⟨toH y hyS, (H.mem_neighborFinset u _).mpr
              (Or.inl (by rw [htoH_e y hyS]; exact (G.mem_neighborFinset x y).mp hy)), htoH_e y hyS⟩
        rw [hbij, G.card_neighborFinset_eq_degree, hdeg x]
  obtain ⟨colH, hcolH_sym, hcolH_inj⟩ := sym_col_of_tait H (cubic6_tait H hH_deg)
  let colOut (u v : Fin 12) : Fin 3 :=
    if hu : u ∉ S then
      if hv : v ∉ S then colH (toH u hu) (toH v hv) else 0
    else 0
  have hHq12 : H.Adj (toH q1 hq1) (toH q2 hq2) := Or.inr (Or.inl ⟨htoH_e q1 hq1, htoH_e q2 hq2⟩)
  refine ⟨colOut, colH (toH q1 hq1) (toH q2 hq2), ?_, ?_, ?_, ?_⟩
  · intro u v
    dsimp only [colOut]
    by_cases hu : u ∉ S <;> by_cases hv : v ∉ S
    · rw [dif_pos hu, dif_pos hv, dif_pos hv, dif_pos hu]; exact hcolH_sym _ _
    · rw [dif_pos hu, dif_neg hv, dif_neg hv]
    · rw [dif_neg hu, dif_pos hv, dif_neg hu]
    · rw [dif_neg hu, dif_neg hv]
  · intro u hu v hv w hw huv huw hvw
    dsimp only [colOut]
    rw [dif_pos hu, dif_pos hv, dif_pos hu, dif_pos hw]
    exact hcolH_inj (toH u hu) (toH v hv) (toH w hw)
      (Or.inl (by rw [htoH_e u hu, htoH_e v hv]; exact huv))
      (Or.inl (by rw [htoH_e u hu, htoH_e w hw]; exact huw))
      (fun h => hvw (htoH_inj v hv w hw h))
  · intro w hw hqw
    dsimp only [colOut]
    rw [dif_pos hq1, dif_pos hw]
    exact hcolH_inj (toH q1 hq1) (toH w hw) (toH q2 hq2)
      (Or.inl (by rw [htoH_e q1 hq1, htoH_e w hw]; exact hqw)) hHq12
      (fun h => hnoq (htoH_inj w hw q2 hq2 h ▸ hqw))
  · intro w hw hqw
    dsimp only [colOut]
    rw [dif_pos hq2, dif_pos hw, hcolH_sym (toH q1 hq1)]
    exact hcolH_inj (toH q2 hq2) (toH w hw) (toH q1 hq1)
      (Or.inl (by rw [htoH_e q2 hq2, htoH_e w hw]; exact hqw)) hHq12.symm
      (fun h => hnoq ((htoH_inj w hw q1 hq1 h ▸ hqw).symm))

private lemma delete_add2_colors (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (S : Finset (Fin 12)) (hSc : Sᶜ.card = 8)
    (p0 p1 p2 p3 a b c d : Fin 12)
    (hp0 : p0 ∈ S) (hp1 : p1 ∈ S) (hp2 : p2 ∈ S) (hp3 : p3 ∈ S)
    (ha : a ∉ S) (hb : b ∉ S) (hc : c ∉ S) (hd : d ∉ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hnoab : ¬ G.Adj a b) (hnocd : ¬ G.Adj c d)
    (he0 : G.Adj p0 a) (he1 : G.Adj p1 b) (he2 : G.Adj p2 c) (he3 : G.Adj p3 d)
    (hcut : ∀ u ∈ S, ∀ v ∉ S, G.Adj u v →
      (u = p0 ∧ v = a) ∨ (u = p1 ∧ v = b) ∨ (u = p2 ∧ v = c) ∨ (u = p3 ∧ v = d)) :
    ∃ (col : Fin 12 → Fin 12 → Fin 3) (α β : Fin 3),
      (∀ u v, col u v = col v u) ∧
      (∀ u ∉ S, ∀ v ∉ S, ∀ w ∉ S, G.Adj u v → G.Adj u w → v ≠ w → col u v ≠ col u w) ∧
      (∀ w ∉ S, G.Adj a w → col a w ≠ α) ∧
      (∀ w ∉ S, G.Adj b w → col b w ≠ α) ∧
      (∀ w ∉ S, G.Adj c w → col c w ≠ β) ∧
      (∀ w ∉ S, G.Adj d w → col d w ≠ β) := by
  let e : Fin 8 ≃ ↥(Sᶜ) := (Sᶜ.equivFinOfCardEq hSc).symm
  let adj' (u v : Fin 8) : Prop :=
    G.Adj (e u).1 (e v).1 ∨
    ((e u).1 = a ∧ (e v).1 = b) ∨ ((e u).1 = b ∧ (e v).1 = a) ∨
    ((e u).1 = c ∧ (e v).1 = d) ∨ ((e u).1 = d ∧ (e v).1 = c)
  let : DecidableRel adj' := fun u v => by dsimp only [adj']; infer_instance
  let H : SimpleGraph (Fin 8) := {
    Adj := adj'
    symm := ⟨fun u v h => by
      rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))⟩
    loopless := ⟨fun u h => by
      rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h.ne rfl
      · exact hab (h1.symm.trans h2)
      · exact hab (h2.symm.trans h1)
      · exact hcd (h1.symm.trans h2)
      · exact hcd (h2.symm.trans h1)⟩
  }
  let : DecidableRel H.Adj := fun u v => inferInstanceAs (Decidable (adj' u v))
  let toH (x : Fin 12) (hx : x ∉ S) : Fin 8 := e.symm ⟨x, Finset.mem_compl.mpr hx⟩
  have htoH_e : ∀ x hx, (e (toH x hx)).1 = x := fun x hx => by
    dsimp only [toH]; rw [e.apply_symm_apply]
  have htoH_inj : ∀ x hx y hy, toH x hx = toH y hy → x = y := fun x hx y hy h => by
    have h1 := congrArg (fun t : Fin 8 => (e t).1) h
    rwa [htoH_e x hx, htoH_e y hy] at h1
  have deg_end : ∀ (u : Fin 8) (p q r : Fin 12) (hp : p ∈ S) (hq : q ∉ S) (hr : r ∉ S),
      (e u).1 = q → G.Adj p q → ¬ G.Adj q r →
      (∀ z ∈ S, G.Adj z q → z = p) →
      (∀ v : Fin 8, H.Adj u v ↔ G.Adj q (e v).1 ∨ (e v).1 = r) →
      H.degree u = 3 := by
    intro u p q r hp _ hr heu hpq hnoqr huniq hiff
    rw [← H.card_neighborFinset_eq_degree]
    have hr_mem : toH r hr ∈ H.neighborFinset u :=
      (H.mem_neighborFinset u _).mpr ((hiff _).mpr (Or.inr (htoH_e r hr)))
    have herase : ((G.neighborFinset q).erase p).card = 2 := by
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset q p).mpr hpq.symm),
        G.card_neighborFinset_eq_degree, hdeg q]
    have hbij : ((H.neighborFinset u).erase (toH r hr)).card = ((G.neighborFinset q).erase p).card := by
      refine Finset.card_bij (fun v _ => (e v).1) ?_ ?_ ?_
      · intro v hv
        have hne : v ≠ toH r hr := (Finset.mem_erase.mp hv).1
        have hadj := (hiff v).mp ((H.mem_neighborFinset u v).mp (Finset.mem_erase.mp hv).2)
        have hvr : (e v).1 ≠ r := fun h => hne (e.injective (Subtype.ext (h.trans (htoH_e r hr).symm)))
        have hGv : G.Adj q (e v).1 := hadj.resolve_right hvr
        have hvS : (e v).1 ∉ S := Finset.mem_compl.mp (e v).2
        exact Finset.mem_erase.mpr ⟨fun h => hvS (h ▸ hp), (G.mem_neighborFinset q _).mpr hGv⟩
      · intro v1 _ v2 _ h; exact e.injective (Subtype.ext h)
      · intro y hy
        have hyp : y ≠ p := (Finset.mem_erase.mp hy).1
        have hyN : y ∈ G.neighborFinset q := (Finset.mem_erase.mp hy).2
        have hyS : y ∉ S := fun h => hyp (huniq y h ((G.mem_neighborFinset q y).mp hyN).symm)
        refine ⟨toH y hyS, Finset.mem_erase.mpr ⟨fun h => hnoqr (htoH_inj y hyS r hr h ▸ (G.mem_neighborFinset q y).mp hyN),
          (H.mem_neighborFinset u _).mpr ((hiff _).mpr (Or.inl (by rw [htoH_e y hyS]; exact (G.mem_neighborFinset q y).mp hyN)))⟩,
          htoH_e y hyS⟩
    rw [Finset.card_erase_of_mem hr_mem, herase] at hbij
    omega
  have hH_deg : ∀ u : Fin 8, H.degree u = 3 := by
    intro u
    let x := (e u).1
    have hx : x ∉ S := Finset.mem_compl.mp (e u).2
    by_cases hxa : x = a
    · exact deg_end u p0 a b hp0 ha hb hxa he0 hnoab
        (fun z hz hza => by
          rcases hcut z hz a ha hza with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨_, h4⟩
          · exact h1
          · exact absurd h2 hab
          · exact absurd h3 hac
          · exact absurd h4 had)
        (fun v => by
          change adj' u v ↔ _
          dsimp only [adj']
          constructor
          · rintro (h | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
            · exact Or.inl (hxa ▸ h)
            · exact Or.inr h2
            · exact absurd (hxa.symm.trans h1) hab
            · exact absurd (hxa.symm.trans h1) hac
            · exact absurd (hxa.symm.trans h1) had
          · rintro (h | h)
            · exact Or.inl (by change G.Adj x (e v).1; rw [hxa]; exact h)
            · exact Or.inr (Or.inl ⟨hxa, h⟩))
    · by_cases hxb : x = b
      · exact deg_end u p1 b a hp1 hb ha hxb he1 (fun h => hnoab h.symm)
          (fun z hz hzb => by
            rcases hcut z hz b hb hzb with ⟨_, h1⟩ | ⟨h2, _⟩ | ⟨_, h3⟩ | ⟨_, h4⟩
            · exact absurd h1.symm hab
            · exact h2
            · exact absurd h3 hbc
            · exact absurd h4 hbd)
          (fun v => by
            change adj' u v ↔ _
            dsimp only [adj']
            constructor
            · rintro (h | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
              · exact Or.inl (hxb ▸ h)
              · exact absurd (hxb.symm.trans h1) hab.symm
              · exact Or.inr h2
              · exact absurd (hxb.symm.trans h1) hbc
              · exact absurd (hxb.symm.trans h1) hbd
            · rintro (h | h)
              · exact Or.inl (by change G.Adj x (e v).1; rw [hxb]; exact h)
              · exact Or.inr (Or.inr (Or.inl ⟨hxb, h⟩)))
      · by_cases hxc : x = c
        · exact deg_end u p2 c d hp2 hc hd hxc he2 hnocd
            (fun z hz hzc => by
              rcases hcut z hz c hc hzc with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨h3, _⟩ | ⟨_, h4⟩
              · exact absurd h1.symm hac
              · exact absurd h2.symm hbc
              · exact h3
              · exact absurd h4 hcd)
            (fun v => by
              change adj' u v ↔ _
              dsimp only [adj']
              constructor
              · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩)
                · exact Or.inl (hxc ▸ h)
                · exact absurd (hxc.symm.trans h1) hac.symm
                · exact absurd (hxc.symm.trans h1) hbc.symm
                · exact Or.inr h2
                · exact absurd (hxc.symm.trans h1) hcd
              · rintro (h | h)
                · exact Or.inl (by change G.Adj x (e v).1; rw [hxc]; exact h)
                · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hxc, h⟩))))
        · by_cases hxd : x = d
          · exact deg_end u p3 d c hp3 hd hc hxd he3 (fun h => hnocd h.symm)
              (fun z hz hzd => by
                rcases hcut z hz d hd hzd with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨h4, _⟩
                · exact absurd h1.symm had
                · exact absurd h2.symm hbd
                · exact absurd h3.symm hcd
                · exact h4)
              (fun v => by
                change adj' u v ↔ _
                dsimp only [adj']
                constructor
                · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩)
                  · exact Or.inl (hxd ▸ h)
                  · exact absurd (hxd.symm.trans h1) had.symm
                  · exact absurd (hxd.symm.trans h1) hbd.symm
                  · exact absurd (hxd.symm.trans h1) hcd.symm
                  · exact Or.inr h2
                · rintro (h | h)
                  · exact Or.inl (by change G.Adj x (e v).1; rw [hxd]; exact h)
                  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hxd, h⟩))))
          · rw [← H.card_neighborFinset_eq_degree]
            have hbij : (H.neighborFinset u).card = (G.neighborFinset x).card := by
              refine Finset.card_bij (fun v _ => (e v).1) ?_ ?_ ?_
              · intro v hv
                rcases (H.mem_neighborFinset u v).mp hv with h | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
                · exact (G.mem_neighborFinset x _).mpr h
                · exact absurd h1 hxa
                · exact absurd h1 hxb
                · exact absurd h1 hxc
                · exact absurd h1 hxd
              · intro v1 _ v2 _ h; exact e.injective (Subtype.ext h)
              · intro y hy
                have hyS : y ∉ S := fun h => by
                  rcases hcut y h x hx ((G.mem_neighborFinset x y).mp hy).symm with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨_, h4⟩
                  · exact hxa h1
                  · exact hxb h2
                  · exact hxc h3
                  · exact hxd h4
                exact ⟨toH y hyS, (H.mem_neighborFinset u _).mpr
                  (Or.inl (by rw [htoH_e y hyS]; exact (G.mem_neighborFinset x y).mp hy)), htoH_e y hyS⟩
            rw [hbij, G.card_neighborFinset_eq_degree, hdeg x]
  obtain ⟨colH, hcolH_sym, hcolH_inj⟩ := sym_col_of_tait H (cubic8_tait H hH_deg)
  let colOut (u v : Fin 12) : Fin 3 :=
    if hu : u ∉ S then
      if hv : v ∉ S then colH (toH u hu) (toH v hv) else 0
    else 0
  have hHab : H.Adj (toH a ha) (toH b hb) := Or.inr (Or.inl ⟨htoH_e a ha, htoH_e b hb⟩)
  have hHcd : H.Adj (toH c hc) (toH d hd) := Or.inr (Or.inr (Or.inr (Or.inl ⟨htoH_e c hc, htoH_e d hd⟩)))
  refine ⟨colOut, colH (toH a ha) (toH b hb), colH (toH c hc) (toH d hd), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    dsimp only [colOut]
    by_cases hu : u ∉ S <;> by_cases hv : v ∉ S
    · rw [dif_pos hu, dif_pos hv, dif_pos hv, dif_pos hu]; exact hcolH_sym _ _
    · rw [dif_pos hu, dif_neg hv, dif_neg hv]
    · rw [dif_neg hu, dif_pos hv, dif_neg hu]
    · rw [dif_neg hu, dif_neg hv]
  · intro u hu v hv w hw huv huw hvw
    dsimp only [colOut]
    rw [dif_pos hu, dif_pos hv, dif_pos hu, dif_pos hw]
    exact hcolH_inj (toH u hu) (toH v hv) (toH w hw)
      (Or.inl (by rw [htoH_e u hu, htoH_e v hv]; exact huv))
      (Or.inl (by rw [htoH_e u hu, htoH_e w hw]; exact huw))
      (fun h => hvw (htoH_inj v hv w hw h))
  · intro w hw haw
    dsimp only [colOut]
    rw [dif_pos ha, dif_pos hw]
    exact hcolH_inj (toH a ha) (toH w hw) (toH b hb)
      (Or.inl (by rw [htoH_e a ha, htoH_e w hw]; exact haw)) hHab
      (fun h => hnoab (htoH_inj w hw b hb h ▸ haw))
  · intro w hw hbw
    dsimp only [colOut]
    rw [dif_pos hb, dif_pos hw, hcolH_sym (toH a ha)]
    exact hcolH_inj (toH b hb) (toH w hw) (toH a ha)
      (Or.inl (by rw [htoH_e b hb, htoH_e w hw]; exact hbw)) hHab.symm
      (fun h => hnoab ((htoH_inj w hw a ha h ▸ hbw).symm))
  · intro w hw hcw
    dsimp only [colOut]
    rw [dif_pos hc, dif_pos hw]
    exact hcolH_inj (toH c hc) (toH w hw) (toH d hd)
      (Or.inl (by rw [htoH_e c hc, htoH_e w hw]; exact hcw)) hHcd
      (fun h => hnocd (htoH_inj w hw d hd h ▸ hcw))
  · intro w hw hdw
    dsimp only [colOut]
    rw [dif_pos hd, dif_pos hw, hcolH_sym (toH c hc)]
    exact hcolH_inj (toH d hd) (toH w hw) (toH c hc)
      (Or.inl (by rw [htoH_e d hd, htoH_e w hw]; exact hdw)) hHcd.symm
      (fun h => hnocd ((htoH_inj w hw c hc h ▸ hdw).symm))

-- Four-cycle gadget lifters & main Fin 12 theorem

private lemma fin3_other_two (a : Fin 3) : a ≠ a + 1 ∧ a ≠ a + 2 ∧ a + 1 ≠ a + 2 := by
  fin_cases a <;> decide

private lemma fin3_third (a b : Fin 3) (hab : a ≠ b) : -(a + b) ≠ a ∧ -(a + b) ≠ b := by
  revert a b hab; decide

private lemma eqP_comm {α : Type*} (u v x y : α) :
    ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) ↔ ((v = x ∧ u = y) ∨ (v = y ∧ u = x)) :=
  ⟨fun h => h.symm.imp And.symm And.symm, fun h => h.symm.imp And.symm And.symm⟩

private lemma not_eqP {α : Type*} {u v x y : α} (h1 : u ≠ x ∨ v ≠ y) (h2 : u ≠ y ∨ v ≠ x) :
    ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) := by
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · rcases h1 with h | h <;> exact h rfl
  · rcases h2 with h | h <;> exact h rfl

private lemma or3_swap {P Q R : Prop} : (P ∨ Q ∨ R) ↔ (Q ∨ P ∨ R) :=
  ⟨fun h => by rcases h with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h),
   fun h => by rcases h with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h)⟩

private lemma or3_swap23 {P Q R : Prop} : (P ∨ Q ∨ R) ↔ (P ∨ R ∨ Q) :=
  ⟨fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h),
   fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)⟩

private lemma or3_rot {P Q R : Prop} : (P ∨ Q ∨ R) ↔ (Q ∨ R ∨ P) :=
  ⟨fun h => by rcases h with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h),
   fun h => by rcases h with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h⟩

private lemma vertex_col_inj {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Fin n → Fin 3)
    {u n1 n2 n3 : Fin n} {c1 c2 c3 : Fin 3}
    (hN : ∀ x, G.Adj u x ↔ x = n1 ∨ x = n2 ∨ x = n3)
    (hc1 : col u n1 = c1) (hc2 : col u n2 = c2) (hc3 : col u n3 = c3)
    (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h23 : c2 ≠ c3) :
    ∀ v w, G.Adj u v → G.Adj u w → v ≠ w → col u v ≠ col u w := by
  intro v w huv huw hvw
  rcases (hN v).mp huv with rfl | rfl | rfl <;> rcases (hN w).mp huw with rfl | rfl | rfl
  · exact absurd rfl hvw
  · rw [hc1, hc2]; exact h12
  · rw [hc1, hc3]; exact h13
  · rw [hc2, hc1]; exact h12.symm
  · exact absurd rfl hvw
  · rw [hc2, hc3]; exact h23
  · rw [hc3, hc1]; exact h13.symm
  · rw [hc3, hc2]; exact h23.symm
  · exact absurd rfl hvw

private lemma gadget_k23 (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : ∀ v, G.degree v = 3) (htri : G.CliqueFree 3)
    (v0 v2 u1 u2 u3 : Fin 12)
    (h02 : v0 ≠ v2) (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3)
    (h01 : G.Adj v0 u1) (h0u2 : G.Adj v0 u2) (h03 : G.Adj v0 u3)
    (h21 : G.Adj v2 u1) (h2u2 : G.Adj v2 u2) (h2u3 : G.Adj v2 u3) :
    TaitColorable G := by
  have hN0 : ∀ x, G.Adj v0 x ↔ x = u1 ∨ x = u2 ∨ x = u3 := by
    have hcard : (G.neighborFinset v0).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdeg v0]
    have hsub : ({u1, u2, u3} : Finset (Fin 12)) ⊆ G.neighborFinset v0 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr h01
      · exact (G.mem_neighborFinset _ _).mpr h0u2
      · exact (G.mem_neighborFinset _ _).mpr h03
    have heq : ({u1, u2, u3} : Finset (Fin 12)) = G.neighborFinset v0 :=
      Finset.eq_of_subset_of_card_le hsub (by simp [hcard, h12, h13, h23])
    intro x
    rw [← G.mem_neighborFinset, ← heq]
    simp
  have hN2 : ∀ x, G.Adj v2 x ↔ x = u1 ∨ x = u2 ∨ x = u3 := by
    have hcard : (G.neighborFinset v2).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdeg v2]
    have hsub : ({u1, u2, u3} : Finset (Fin 12)) ⊆ G.neighborFinset v2 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr h21
      · exact (G.mem_neighborFinset _ _).mpr h2u2
      · exact (G.mem_neighborFinset _ _).mpr h2u3
    have heq : ({u1, u2, u3} : Finset (Fin 12)) = G.neighborFinset v2 :=
      Finset.eq_of_subset_of_card_le hsub (by simp [hcard, h12, h13, h23])
    intro x
    rw [← G.mem_neighborFinset, ← heq]
    simp
  obtain ⟨q1, hq1_0, hq1_2, hu1q1, hNu1⟩ := third_neighbor G hdeg h02 h01.symm h21.symm
  obtain ⟨q2, hq2_0, hq2_2, hu2q2, hNu2⟩ := third_neighbor G hdeg h02 h0u2.symm h2u2.symm
  obtain ⟨q3, hq3_0, hq3_2, hu3q3, hNu3⟩ := third_neighbor G hdeg h02 h03.symm h2u3.symm
  have hS_disj : ∀ {u q : Fin 12}, (u = u1 ∨ u = u2 ∨ u = u3) → G.Adj u q → q ≠ v0 → q ≠ v2 →
      q ≠ u1 ∧ q ≠ u2 ∧ q ≠ u3 := by
    intro u q hu huq _ _
    rcases hu with rfl | rfl | rfl
    · exact ⟨huq.ne.symm, fun h => not_triangle htri h01 h0u2 (h ▸ huq), fun h => not_triangle htri h01 h03 (h ▸ huq)⟩
    · exact ⟨fun h => not_triangle htri h0u2 h01 (h ▸ huq), huq.ne.symm, fun h => not_triangle htri h0u2 h03 (h ▸ huq)⟩
    · exact ⟨fun h => not_triangle htri h03 h01 (h ▸ huq), fun h => not_triangle htri h03 h0u2 (h ▸ huq), huq.ne.symm⟩
  let S : Finset (Fin 12) := {v0, v2, u1, u2, u3}
  have hScard : S.card = 5 := by
    simp only [S, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
      Finset.card_singleton, not_or, h02, h01.ne, h0u2.ne, h03.ne, h21.ne, h2u2.ne, h2u3.ne,
      h12, h13, h23, not_false_eq_true, and_self]
  have hSc_card : Sᶜ.card = 7 := by rw [Finset.card_compl, Fintype.card_fin, hScard]
  have hq1_notS : q1 ∉ S := by
    have h := hS_disj (Or.inl rfl) hu1q1 hq1_0 hq1_2
    simp [S, hq1_0, hq1_2, h.1, h.2.1, h.2.2]
  have hq2_notS : q2 ∉ S := by
    have h := hS_disj (Or.inr (Or.inl rfl)) hu2q2 hq2_0 hq2_2
    simp [S, hq2_0, hq2_2, h.1, h.2.1, h.2.2]
  have hq3_notS : q3 ∉ S := by
    have h := hS_disj (Or.inr (Or.inr rfl)) hu3q3 hq3_0 hq3_2
    simp [S, hq3_0, hq3_2, h.1, h.2.1, h.2.2]
  have hcutS : ∀ u ∈ S, ∀ v ∉ S, G.Adj u v → (u = u1 ∧ v = q1) ∨ (u = u2 ∧ v = q2) ∨ (u = u3 ∧ v = q3) := by
    intro u hu v hv huv
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exfalso; rcases (hN0 v).mp huv with rfl | rfl | rfl <;> exact hv (by simp [S])
    · exfalso; rcases (hN2 v).mp huv with rfl | rfl | rfl <;> exact hv (by simp [S])
    · rcases (hNu1 v).mp huv with rfl | rfl | rfl
      · exact absurd (by simp [S]) hv
      · exact absurd (by simp [S]) hv
      · exact Or.inl ⟨rfl, rfl⟩
    · rcases (hNu2 v).mp huv with rfl | rfl | rfl
      · exact absurd (by simp [S]) hv
      · exact absurd (by simp [S]) hv
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rcases (hNu3 v).mp huv with rfl | rfl | rfl
      · exact absurd (by simp [S]) hv
      · exact absurd (by simp [S]) hv
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  -- Helper for the case where two of {u1, u2, u3} share their outside neighbor
  have share_case : ∀ (a1 a2 a3 p q : Fin 12),
      a1 ≠ a2 → a1 ≠ a3 → a2 ≠ a3 →
      (∀ x, G.Adj v0 x ↔ x = a1 ∨ x = a2 ∨ x = a3) →
      (∀ x, G.Adj v2 x ↔ x = a1 ∨ x = a2 ∨ x = a3) →
      (∀ x, G.Adj a1 x ↔ x = v0 ∨ x = v2 ∨ x = p) →
      (∀ x, G.Adj a2 x ↔ x = v0 ∨ x = v2 ∨ x = p) →
      (∀ x, G.Adj a3 x ↔ x = v0 ∨ x = v2 ∨ x = q) →
      p ∉ ({v0, v2, a1, a2, a3} : Finset (Fin 12)) →
      q ∉ ({v0, v2, a1, a2, a3} : Finset (Fin 12)) →
      TaitColorable G := by
    intro a1 a2 a3 p q ha12 ha13 ha23 hN0' hN2' hNa1 hNa2 hNa3 hpS hqS
    have h0a1 : G.Adj v0 a1 := (hN0' a1).mpr (Or.inl rfl)
    have h0a2 : G.Adj v0 a2 := (hN0' a2).mpr (Or.inr (Or.inl rfl))
    have h0a3 : G.Adj v0 a3 := (hN0' a3).mpr (Or.inr (Or.inr rfl))
    have h2a1 : G.Adj v2 a1 := (hN2' a1).mpr (Or.inl rfl)
    have h2a2 : G.Adj v2 a2 := (hN2' a2).mpr (Or.inr (Or.inl rfl))
    have h2a3 : G.Adj v2 a3 := (hN2' a3).mpr (Or.inr (Or.inr rfl))
    have ha1p : G.Adj a1 p := (hNa1 p).mpr (Or.inr (Or.inr rfl))
    have ha2p : G.Adj a2 p := (hNa2 p).mpr (Or.inr (Or.inr rfl))
    have ha3q : G.Adj a3 q := (hNa3 q).mpr (Or.inr (Or.inr rfl))
    let S6 : Finset (Fin 12) := {v0, v2, a1, a2, a3, p}
    have hS5_card : ({v0, v2, a1, a2, a3} : Finset (Fin 12)).card = 5 := by
      simp only [Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
        Finset.card_singleton, not_or, h02, h0a1.ne, h0a2.ne, h0a3.ne, h2a1.ne, h2a2.ne, h2a3.ne,
        ha12, ha13, ha23, not_false_eq_true, and_self]
    have hS6_eq : S6 = insert p {v0, v2, a1, a2, a3} := by
      ext x; simp only [S6, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
    have hS6_card : S6.card = 6 := by
      rw [hS6_eq, Finset.card_insert_of_notMem hpS, hS5_card]
    have hpq : p ≠ q := by
      intro heq; subst heq
      obtain ⟨u, hu, v, hv, huv⟩ := no_closed_proper_subset G hconn S6 ⟨v0, by simp [S6]⟩ (by omega)
      simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · rcases (hN0' v).mp huv with rfl | rfl | rfl <;> exact hv (by simp [S6])
      · rcases (hN2' v).mp huv with rfl | rfl | rfl <;> exact hv (by simp [S6])
      · rcases (hNa1 v).mp huv with rfl | rfl | rfl <;> exact hv (by simp [S6])
      · rcases (hNa2 v).mp huv with rfl | rfl | rfl <;> exact hv (by simp [S6])
      · rcases (hNa3 v).mp huv with rfl | rfl | rfl <;> exact hv (by simp [S6])
      · have hcardp : (G.neighborFinset u).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdeg u]
        have hsub : ({a1, a2, a3} : Finset (Fin 12)) ⊆ G.neighborFinset u := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact (G.mem_neighborFinset _ _).mpr ha1p.symm
          · exact (G.mem_neighborFinset _ _).mpr ha2p.symm
          · exact (G.mem_neighborFinset _ _).mpr ha3q.symm
        have heqp : ({a1, a2, a3} : Finset (Fin 12)) = G.neighborFinset u :=
          Finset.eq_of_subset_of_card_le hsub (by simp [hcardp, ha12, ha13, ha23])
        have hv_in : v ∈ ({a1, a2, a3} : Finset (Fin 12)) := heqp ▸ (G.mem_neighborFinset u v).mpr huv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
        rcases hv_in with rfl | rfl | rfl <;> exact hv (by simp [S6])
    obtain ⟨r, hra1, hra2, hpr, hNp⟩ := third_neighbor G hdeg ha12 ha1p.symm ha2p.symm
    have hr_notS6 : r ∉ S6 := by
      simp only [S6, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => ?_, fun h => ?_, hra1, hra2, fun h => ?_, hpr.ne.symm⟩
      · subst h; exact not_triangle htri ha1p.symm hpr h0a1.symm
      · subst h; exact not_triangle htri ha1p.symm hpr h2a1.symm
      · subst h
        rcases (hNa3 p).mp hpr.symm with h1 | h2 | h3
        · exact hpS (by simp [h1])
        · exact hpS (by simp [h2])
        · exact hpq h3
    have hq_notS6 : q ∉ S6 := by
      rw [hS6_eq]; simp [hpq.symm, hqS]
    have hqr : q ≠ r := by
      intro heq; subst heq
      let R7 : Finset (Fin 12) := insert q S6
      have hR7c : R7.card = 7 := by rw [Finset.card_insert_of_notMem hq_notS6, hS6_card]
      have hR7cc : R7ᶜ.card = 5 := by rw [Finset.card_compl, Fintype.card_fin, hR7c]
      have hcut7 : ∑ w ∈ R7, (G.neighborFinset w ∩ R7ᶜ).card ≤ 1 := by
        have hzero : ∀ w ∈ S6, (G.neighborFinset w ∩ R7ᶜ).card = 0 := by
          intro w hw
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro z hz
          have hwz : G.Adj w z := (G.mem_neighborFinset w z).mp (Finset.mem_inter.mp hz).1
          have hzout : z ∉ R7 := Finset.mem_compl.mp (Finset.mem_inter.mp hz).2
          simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
          · rcases (hN0' z).mp hwz with rfl | rfl | rfl <;> exact hzout (by simp [R7, S6])
          · rcases (hN2' z).mp hwz with rfl | rfl | rfl <;> exact hzout (by simp [R7, S6])
          · rcases (hNa1 z).mp hwz with rfl | rfl | rfl <;> exact hzout (by simp [R7, S6])
          · rcases (hNa2 z).mp hwz with rfl | rfl | rfl <;> exact hzout (by simp [R7, S6])
          · rcases (hNa3 z).mp hwz with rfl | rfl | rfl <;> exact hzout (by simp [R7, S6])
          · rcases (hNp z).mp hwz with rfl | rfl | rfl <;> exact hzout (by simp [R7, S6])
        rw [Finset.sum_insert hq_notS6, Finset.sum_eq_zero hzero, add_zero]
        have hsub : G.neighborFinset q ∩ R7ᶜ ⊆ ((G.neighborFinset q).erase a3).erase p := by
          intro z hz
          have hqz : G.Adj q z := (G.mem_neighborFinset q z).mp (Finset.mem_inter.mp hz).1
          have hzout : z ∉ R7 := Finset.mem_compl.mp (Finset.mem_inter.mp hz).2
          exact Finset.mem_erase.mpr ⟨fun h => hzout (by simp [R7, S6, h]),
            Finset.mem_erase.mpr ⟨fun h => hzout (by simp [R7, S6, h]), (G.mem_neighborFinset q z).mpr hqz⟩⟩
        have hle := Finset.card_le_card hsub
        have ha3_ne_p : p ≠ a3 := fun h => hpS (by simp [h])
        have hmp : p ∈ (G.neighborFinset q).erase a3 :=
          Finset.mem_erase.mpr ⟨ha3_ne_p, (G.mem_neighborFinset q p).mpr hpr.symm⟩
        rw [Finset.card_erase_of_mem hmp,
          Finset.card_erase_of_mem ((G.mem_neighborFinset q a3).mpr ha3q.symm),
          G.card_neighborFinset_eq_degree, hdeg q] at hle
        exact hle
      have hid := cut_sum_identity G hdeg R7
      rw [hR7cc] at hid
      exact no_5set_ge_14 G hdeg htri R7ᶜ hR7cc (by omega)
    have hnoqr : ¬ G.Adj q r := by
      intro hqr_adj
      let R8 : Finset (Fin 12) := insert q (insert r S6)
      have hq_not7 : q ∉ insert r S6 := by simp [hqr, hq_notS6]
      have hR8c : R8.card = 8 := by
        rw [Finset.card_insert_of_notMem hq_not7, Finset.card_insert_of_notMem hr_notS6, hS6_card]
      have hR8cc : R8ᶜ.card = 4 := by rw [Finset.card_compl, Fintype.card_fin, hR8c]
      have hcut8 : ∑ w ∈ R8, (G.neighborFinset w ∩ R8ᶜ).card ≤ 2 := by
        have hzero : ∀ w ∈ S6, (G.neighborFinset w ∩ R8ᶜ).card = 0 := by
          intro w hw
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro z hz
          have hwz : G.Adj w z := (G.mem_neighborFinset w z).mp (Finset.mem_inter.mp hz).1
          have hzout : z ∉ R8 := Finset.mem_compl.mp (Finset.mem_inter.mp hz).2
          simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
          · rcases (hN0' z).mp hwz with rfl | rfl | rfl <;> exact hzout (by simp [R8, S6])
          · rcases (hN2' z).mp hwz with rfl | rfl | rfl <;> exact hzout (by simp [R8, S6])
          · rcases (hNa1 z).mp hwz with rfl | rfl | rfl <;> exact hzout (by simp [R8, S6])
          · rcases (hNa2 z).mp hwz with rfl | rfl | rfl <;> exact hzout (by simp [R8, S6])
          · rcases (hNa3 z).mp hwz with rfl | rfl | rfl <;> exact hzout (by simp [R8, S6])
          · rcases (hNp z).mp hwz with rfl | rfl | rfl <;> exact hzout (by simp [R8, S6])
        have hqle1 : (G.neighborFinset q ∩ R8ᶜ).card ≤ 1 := by
          have hsub : G.neighborFinset q ∩ R8ᶜ ⊆ ((G.neighborFinset q).erase a3).erase r := by
            intro z hz
            have hqz : G.Adj q z := (G.mem_neighborFinset q z).mp (Finset.mem_inter.mp hz).1
            have hzout : z ∉ R8 := Finset.mem_compl.mp (Finset.mem_inter.mp hz).2
            exact Finset.mem_erase.mpr ⟨fun h => hzout (by simp [R8, h]),
              Finset.mem_erase.mpr ⟨fun h => hzout (by simp [R8, S6, h]), (G.mem_neighborFinset q z).mpr hqz⟩⟩
          have hle := Finset.card_le_card hsub
          have hra3 : r ≠ a3 := fun h => hr_notS6 (by simp [S6, h])
          have hmr : r ∈ (G.neighborFinset q).erase a3 :=
            Finset.mem_erase.mpr ⟨hra3, (G.mem_neighborFinset q r).mpr hqr_adj⟩
          rw [Finset.card_erase_of_mem hmr,
            Finset.card_erase_of_mem ((G.mem_neighborFinset q a3).mpr ha3q.symm),
            G.card_neighborFinset_eq_degree, hdeg q] at hle
          exact hle
        have hrle1 : (G.neighborFinset r ∩ R8ᶜ).card ≤ 1 := by
          have hsub : G.neighborFinset r ∩ R8ᶜ ⊆ ((G.neighborFinset r).erase p).erase q := by
            intro z hz
            have hrz : G.Adj r z := (G.mem_neighborFinset r z).mp (Finset.mem_inter.mp hz).1
            have hzout : z ∉ R8 := Finset.mem_compl.mp (Finset.mem_inter.mp hz).2
            exact Finset.mem_erase.mpr ⟨fun h => hzout (by simp [R8, h]),
              Finset.mem_erase.mpr ⟨fun h => hzout (by simp [R8, S6, h]), (G.mem_neighborFinset r z).mpr hrz⟩⟩
          have hle := Finset.card_le_card hsub
          have hmq : q ∈ (G.neighborFinset r).erase p :=
            Finset.mem_erase.mpr ⟨hpq.symm, (G.mem_neighborFinset r q).mpr hqr_adj.symm⟩
          rw [Finset.card_erase_of_mem hmq,
            Finset.card_erase_of_mem ((G.mem_neighborFinset r p).mpr hpr.symm),
            G.card_neighborFinset_eq_degree, hdeg r] at hle
          exact hle
        rw [Finset.sum_insert hq_not7, Finset.sum_insert hr_notS6, Finset.sum_eq_zero hzero, add_zero]
        omega
      have hid := cut_sum_identity G hdeg R8
      rw [hR8cc] at hid
      exact no_4set_ge_10 G htri R8ᶜ hR8cc (by omega)
    have hS6c : S6ᶜ.card = 6 := by rw [Finset.card_compl, Fintype.card_fin, hS6_card]
    have hcut6 : ∀ u ∈ S6, ∀ v ∉ S6, G.Adj u v → (u = a3 ∧ v = q) ∨ (u = p ∧ v = r) := by
      intro u hu v hv huv
      simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; rcases (hN0' v).mp huv with rfl | rfl | rfl <;> exact hv (by simp [S6])
      · exfalso; rcases (hN2' v).mp huv with rfl | rfl | rfl <;> exact hv (by simp [S6])
      · exfalso; rcases (hNa1 v).mp huv with rfl | rfl | rfl <;> exact hv (by simp [S6])
      · exfalso; rcases (hNa2 v).mp huv with rfl | rfl | rfl <;> exact hv (by simp [S6])
      · rcases (hNa3 v).mp huv with rfl | rfl | rfl
        · exact absurd (by simp [S6]) hv
        · exact absurd (by simp [S6]) hv
        · exact Or.inl ⟨rfl, rfl⟩
      · rcases (hNp v).mp huv with rfl | rfl | rfl
        · exact absurd (by simp [S6]) hv
        · exact absurd (by simp [S6]) hv
        · exact Or.inr ⟨rfl, rfl⟩
    obtain ⟨colOut, α, hsym_out, hinj_out, hq_av, hr_av⟩ :=
      delete_add1_colors G hdeg S6 hS6c a3 p q r (by simp [S6]) (by simp [S6])
        hq_notS6 hr_notS6 hqr hnoqr ha3q hpr hcut6
    let β : Fin 3 := α + 1
    let γ : Fin 3 := α + 2
    have hαβγ := fin3_other_two α
    have hαβ : α ≠ β := hαβγ.1
    have hαγ : α ≠ γ := hαβγ.2.1
    have hβγ : β ≠ γ := hαβγ.2.2
    let eqP (u v x y : Fin 12) : Prop := (u = x ∧ v = y) ∨ (u = y ∧ v = x)
    let innerCol (u v : Fin 12) : Fin 3 :=
      if eqP u v p a1 ∨ eqP u v a3 v0 ∨ eqP u v a2 v2 then β
      else if eqP u v p a2 ∨ eqP u v a3 v2 ∨ eqP u v a1 v0 then γ
      else α
    let col (u v : Fin 12) : Fin 3 :=
      if u ∈ S6 then
        if v ∈ S6 then innerCol u v else α
      else
        if v ∈ S6 then α else colOut u v
    have hinner_sym : ∀ u v, innerCol u v = innerCol v u := fun u v => by
      have hc (x y : Fin 12) : eqP u v x y ↔ eqP v u x y :=
        ⟨fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩),
         fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩
      dsimp only [innerCol]
      exact if_congr (or_congr (hc p a1) (or_congr (hc a3 v0) (hc a2 v2))) rfl
        (if_congr (or_congr (hc p a2) (or_congr (hc a3 v2) (hc a1 v0))) rfl rfl)
    have hcol_sym : ∀ u v, col u v = col v u := by
      intro u v; dsimp only [col]
      by_cases hu : u ∈ S6 <;> by_cases hv : v ∈ S6
      · rw [if_pos hu, if_pos hv, if_pos hv, if_pos hu]; exact hinner_sym u v
      · rw [if_pos hu, if_neg hv, if_neg hv, if_pos hu]
      · rw [if_neg hu, if_pos hv, if_pos hv, if_neg hu]
      · rw [if_neg hu, if_neg hv, if_neg hv, if_neg hu]; exact hsym_out u v
    have hp0 : p ≠ v0 := fun h => hpS (by simp [h])
    have hp2 : p ≠ v2 := fun h => hpS (by simp [h])
    have hpa1 : p ≠ a1 := ha1p.ne.symm
    have hpa2 : p ≠ a2 := ha2p.ne.symm
    have hpa3 : p ≠ a3 := fun h => hpS (by simp [h])
    have hv0S6 : v0 ∈ S6 := by simp [S6]
    have hv2S6 : v2 ∈ S6 := by simp [S6]
    have ha1S6 : a1 ∈ S6 := by simp [S6]
    have ha2S6 : a2 ∈ S6 := by simp [S6]
    have ha3S6 : a3 ∈ S6 := by simp [S6]
    have hpS6 : p ∈ S6 := by simp [S6]
    have hc_pa1 : col p a1 = β := by
      dsimp only [col, innerCol]; rw [if_pos hpS6, if_pos ha1S6, if_pos (Or.inl (Or.inl ⟨rfl, rfl⟩))]
    have hc_a3v0 : col a3 v0 = β := by
      dsimp only [col, innerCol]; rw [if_pos ha3S6, if_pos hv0S6, if_pos (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))]
    have hc_a2v2 : col a2 v2 = β := by
      dsimp only [col, innerCol]; rw [if_pos ha2S6, if_pos hv2S6, if_pos (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))]
    have hc_pa2 : col p a2 = γ := by
      dsimp only [col, innerCol]; rw [if_pos hpS6, if_pos ha2S6]
      rw [if_neg (by
        rintro (h | h | h)
        · exact not_eqP (Or.inr ha12.symm) (Or.inl hpa1) h
        · exact not_eqP (Or.inl hpa3) (Or.inl hp0) h
        · exact not_eqP (Or.inl hpa2) (Or.inl hp2) h)]
      rw [if_pos (Or.inl (Or.inl ⟨rfl, rfl⟩))]
    have hc_a3v2 : col a3 v2 = γ := by
      dsimp only [col, innerCol]; rw [if_pos ha3S6, if_pos hv2S6]
      rw [if_neg (by
        rintro (h | h | h)
        · exact not_eqP (Or.inl hpa3.symm) (Or.inl ha13.symm) h
        · exact not_eqP (Or.inr h02.symm) (Or.inl h0a3.ne.symm) h
        · exact not_eqP (Or.inl ha23.symm) (Or.inl h2a3.ne.symm) h)]
      rw [if_pos (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))]
    have hc_a1v0 : col a1 v0 = γ := by
      dsimp only [col, innerCol]; rw [if_pos ha1S6, if_pos hv0S6]
      rw [if_neg (by
        rintro (h | h | h)
        · exact not_eqP (Or.inl hpa1.symm) (Or.inr hp0.symm) h
        · exact not_eqP (Or.inl ha13) (Or.inl h0a1.ne.symm) h
        · exact not_eqP (Or.inl ha12) (Or.inl h2a1.ne.symm) h)]
      rw [if_pos (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))]
    have hc_v0a2 : col v0 a2 = α := by
      dsimp only [col, innerCol]; rw [if_pos hv0S6, if_pos ha2S6]
      rw [if_neg (by
        rintro (h | h | h)
        · exact not_eqP (Or.inl hp0.symm) (Or.inl h0a1.ne) h
        · exact not_eqP (Or.inl h0a3.ne) (Or.inr ha23) h
        · exact not_eqP (Or.inl h0a2.ne) (Or.inl h02) h)]
      rw [if_neg (by
        rintro (h | h | h)
        · exact not_eqP (Or.inl hp0.symm) (Or.inl h0a2.ne) h
        · exact not_eqP (Or.inl h0a3.ne) (Or.inl h02) h
        · exact not_eqP (Or.inl h0a1.ne) (Or.inr ha12.symm) h)]
    have hc_v2a1 : col v2 a1 = α := by
      dsimp only [col, innerCol]; rw [if_pos hv2S6, if_pos ha1S6]
      rw [if_neg (by
        rintro (h | h | h)
        · exact not_eqP (Or.inl hp2.symm) (Or.inl h2a1.ne) h
        · exact not_eqP (Or.inl h2a3.ne) (Or.inl h02.symm) h
        · exact not_eqP (Or.inl h2a2.ne) (Or.inr ha12) h)]
      rw [if_neg (by
        rintro (h | h | h)
        · exact not_eqP (Or.inl hp2.symm) (Or.inl h2a2.ne) h
        · exact not_eqP (Or.inl h2a3.ne) (Or.inr ha13) h
        · exact not_eqP (Or.inl h2a1.ne) (Or.inl h02.symm) h)]
    have hc_a3q : col a3 q = α := by dsimp only [col]; rw [if_pos ha3S6, if_neg hq_notS6]
    have hc_pr : col p r = α := by dsimp only [col]; rw [if_pos hpS6, if_neg hr_notS6]
    apply tait_of_sym_col G col hcol_sym
    intro u v w huv huw hvw
    by_cases huS : u ∈ S6
    · simp only [S6, Finset.mem_insert, Finset.mem_singleton] at huS
      rcases huS with rfl | rfl | rfl | rfl | rfl | rfl
      · exact vertex_col_inj G col hN0' ((hcol_sym _ _).trans hc_a1v0) hc_v0a2 ((hcol_sym _ _).trans hc_a3v0) hαγ.symm hβγ.symm hαβ v w huv huw hvw
      · exact vertex_col_inj G col hN2' hc_v2a1 ((hcol_sym _ _).trans hc_a2v2) ((hcol_sym _ _).trans hc_a3v2) hαβ hαγ hβγ v w huv huw hvw
      · exact vertex_col_inj G col hNa1 hc_a1v0 ((hcol_sym _ _).trans hc_v2a1) ((hcol_sym _ _).trans hc_pa1) hαγ.symm hβγ.symm hαβ v w huv huw hvw
      · exact vertex_col_inj G col hNa2 ((hcol_sym _ _).trans hc_v0a2) hc_a2v2 ((hcol_sym _ _).trans hc_pa2) hαβ hαγ hβγ v w huv huw hvw
      · exact vertex_col_inj G col hNa3 hc_a3v0 hc_a3v2 hc_a3q hβγ hαβ.symm hαγ.symm v w huv huw hvw
      · exact vertex_col_inj G col hNp hc_pa1 hc_pa2 hc_pr hβγ hαβ.symm hαγ.symm v w huv huw hvw
    · by_cases hvS : v ∈ S6
      · by_cases hwS : w ∈ S6
        · exfalso
          rcases hcut6 v hvS u huS huv.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hcut6 w hwS u huS huw.symm with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
          · exact hvw rfl
          · exact hqr h2
          · exact hqr h2.symm
          · exact hvw rfl
        · simp only [col, if_neg huS, if_pos hvS, if_neg hwS]
          rcases hcut6 v hvS u huS huv.symm with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact (hq_av w hwS huw).symm
          · exact (hr_av w hwS huw).symm
      · by_cases hwS : w ∈ S6
        · simp only [col, if_neg huS, if_neg hvS, if_pos hwS]
          rcases hcut6 w hwS u huS huw.symm with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact hq_av v hvS huv
          · exact hr_av v hvS huv
        · simp only [col, if_neg huS, if_neg hvS, if_neg hwS]
          exact hinj_out u huS v hvS w hwS huv huw hvw
  by_cases h12q : q1 = q2
  · subst h12q
    exact share_case u1 u2 u3 q1 q3 h12 h13 h23 hN0 hN2 hNu1 hNu2 hNu3 hq1_notS hq3_notS
  · by_cases h13q : q1 = q3
    · subst h13q
      exact share_case u1 u3 u2 q1 q2 h13 h12 h23.symm
        (fun x => (hN0 x).trans or3_swap23) (fun x => (hN2 x).trans or3_swap23)
        hNu1 hNu3 hNu2
        (by intro h; apply hq1_notS; simp only [S, Finset.mem_insert, Finset.mem_singleton] at h ⊢
            rcases h with rfl | rfl | rfl | rfl | rfl <;> simp)
        (by intro h; apply hq2_notS; simp only [S, Finset.mem_insert, Finset.mem_singleton] at h ⊢
            rcases h with rfl | rfl | rfl | rfl | rfl <;> simp)
    · by_cases h23q : q2 = q3
      · subst h23q
        exact share_case u2 u3 u1 q2 q1 h23 h12.symm h13.symm
          (fun x => (hN0 x).trans or3_rot) (fun x => (hN2 x).trans or3_rot)
          hNu2 hNu3 hNu1
          (by intro h; apply hq2_notS; simp only [S, Finset.mem_insert, Finset.mem_singleton] at h ⊢
              rcases h with rfl | rfl | rfl | rfl | rfl <;> simp)
          (by intro h; apply hq1_notS; simp only [S, Finset.mem_insert, Finset.mem_singleton] at h ⊢
              rcases h with rfl | rfl | rfl | rfl | rfl <;> simp)
      · obtain ⟨colOut, α, β, γ, hαβ, hαγ, hβγ, hsym_out, hinj_out, hq1_av, hq2_av, hq3_av⟩ :=
          contract3_colors G hdeg cubic8_tait S hSc_card u1 u2 u3 q1 q2 q3
            hq1_notS hq2_notS hq3_notS h12q h13q h23q hu1q1 hu2q2 hu3q3
            (by simp [S]) (by simp [S]) (by simp [S]) hcutS
        let eqP (u v x y : Fin 12) : Prop := (u = x ∧ v = y) ∨ (u = y ∧ v = x)
        let innerCol (u v : Fin 12) : Fin 3 :=
          if eqP u v v0 u1 ∨ eqP u v v2 u3 then β
          else if eqP u v v0 u2 ∨ eqP u v v2 u1 then γ
          else α
        let exitCol (u : Fin 12) : Fin 3 :=
          if u = u1 then α else if u = u2 then β else γ
        let col (u v : Fin 12) : Fin 3 :=
          if u ∈ S then
            if v ∈ S then innerCol u v else exitCol u
          else
            if v ∈ S then exitCol v else colOut u v
        have hinner_sym : ∀ u v, innerCol u v = innerCol v u := fun u v => by
          have hc (x y : Fin 12) : eqP u v x y ↔ eqP v u x y :=
            ⟨fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩),
             fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩
          dsimp only [innerCol]
          exact if_congr (or_congr (hc v0 u1) (hc v2 u3)) rfl
            (if_congr (or_congr (hc v0 u2) (hc v2 u1)) rfl rfl)
        have hcol_sym : ∀ u v, col u v = col v u := by
          intro u v; dsimp only [col]
          by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
          · rw [if_pos hu, if_pos hv, if_pos hv, if_pos hu]; exact hinner_sym u v
          · rw [if_pos hu, if_neg hv, if_neg hv, if_pos hu]
          · rw [if_neg hu, if_pos hv, if_pos hv, if_neg hu]
          · rw [if_neg hu, if_neg hv, if_neg hv, if_neg hu]; exact hsym_out u v
        have hv0S : v0 ∈ S := by simp [S]
        have hv2S : v2 ∈ S := by simp [S]
        have hu1S : u1 ∈ S := by simp [S]
        have hu2S : u2 ∈ S := by simp [S]
        have hu3S : u3 ∈ S := by simp [S]
        have hc_01 : col v0 u1 = β := by
          dsimp only [col, innerCol]; rw [if_pos hv0S, if_pos hu1S, if_pos (Or.inl (Or.inl ⟨rfl, rfl⟩))]
        have hc_23 : col v2 u3 = β := by
          dsimp only [col, innerCol]; rw [if_pos hv2S, if_pos hu3S, if_pos (Or.inr (Or.inl ⟨rfl, rfl⟩))]
        have hc_02 : col v0 u2 = γ := by
          dsimp only [col, innerCol]; rw [if_pos hv0S, if_pos hu2S]
          rw [if_neg (by
            rintro (h | h)
            · exact not_eqP (Or.inr h12.symm) (Or.inl h01.ne) h
            · exact not_eqP (Or.inl h02) (Or.inl h03.ne) h)]
          rw [if_pos (Or.inl (Or.inl ⟨rfl, rfl⟩))]
        have hc_21 : col v2 u1 = γ := by
          dsimp only [col, innerCol]; rw [if_pos hv2S, if_pos hu1S]
          rw [if_neg (by
            rintro (h | h)
            · exact not_eqP (Or.inl h02.symm) (Or.inl h21.ne) h
            · exact not_eqP (Or.inr h13) (Or.inl h2u3.ne) h)]
          rw [if_pos (Or.inr (Or.inl ⟨rfl, rfl⟩))]
        have hc_03 : col v0 u3 = α := by
          dsimp only [col, innerCol]; rw [if_pos hv0S, if_pos hu3S]
          rw [if_neg (by
            rintro (h | h)
            · exact not_eqP (Or.inr h13.symm) (Or.inl h01.ne) h
            · exact not_eqP (Or.inl h02) (Or.inl h03.ne) h)]
          rw [if_neg (by
            rintro (h | h)
            · exact not_eqP (Or.inr h23.symm) (Or.inl h0u2.ne) h
            · exact not_eqP (Or.inl h02) (Or.inl h01.ne) h)]
        have hc_22 : col v2 u2 = α := by
          dsimp only [col, innerCol]; rw [if_pos hv2S, if_pos hu2S]
          rw [if_neg (by
            rintro (h | h)
            · exact not_eqP (Or.inl h02.symm) (Or.inl h21.ne) h
            · exact not_eqP (Or.inr h23) (Or.inl h2u3.ne) h)]
          rw [if_neg (by
            rintro (h | h)
            · exact not_eqP (Or.inl h02.symm) (Or.inl h2u2.ne) h
            · exact not_eqP (Or.inr h12.symm) (Or.inl h21.ne) h)]
        have hc_u1q : col u1 q1 = α := by
          dsimp only [col, exitCol]; rw [if_pos hu1S, if_neg hq1_notS, if_pos rfl]
        have hc_u2q : col u2 q2 = β := by
          dsimp only [col, exitCol]; rw [if_pos hu2S, if_neg hq2_notS, if_neg h12.symm, if_pos rfl]
        have hc_u3q : col u3 q3 = γ := by
          dsimp only [col, exitCol]; rw [if_pos hu3S, if_neg hq3_notS, if_neg h13.symm, if_neg h23.symm]
        apply tait_of_sym_col G col hcol_sym
        intro u v w huv huw hvw
        by_cases huS : u ∈ S
        · simp only [S, Finset.mem_insert, Finset.mem_singleton] at huS
          rcases huS with rfl | rfl | rfl | rfl | rfl
          · exact vertex_col_inj G col hN0 hc_01 hc_02 hc_03 hβγ hαβ.symm hαγ.symm v w huv huw hvw
          · exact vertex_col_inj G col hN2 hc_21 hc_22 hc_23 hαγ.symm hβγ.symm hαβ v w huv huw hvw
          · exact vertex_col_inj G col hNu1 ((hcol_sym _ _).trans hc_01) ((hcol_sym _ _).trans hc_21) hc_u1q hβγ hαβ.symm hαγ.symm v w huv huw hvw
          · exact vertex_col_inj G col hNu2 ((hcol_sym _ _).trans hc_02) ((hcol_sym _ _).trans hc_22) hc_u2q hαγ.symm hβγ.symm hαβ v w huv huw hvw
          · exact vertex_col_inj G col hNu3 ((hcol_sym _ _).trans hc_03) ((hcol_sym _ _).trans hc_23) hc_u3q hαβ hαγ hβγ v w huv huw hvw
        · by_cases hvS : v ∈ S
          · by_cases hwS : w ∈ S
            · exfalso
              rcases hcutS v hvS u huS huv.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              rcases hcutS w hwS u huS huw.symm with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
              · exact hvw rfl
              · exact h12q h2
              · exact h13q h2
              · exact h12q h2.symm
              · exact hvw rfl
              · exact h23q h2
              · exact h13q h2.symm
              · exact h23q h2.symm
              · exact hvw rfl
            · simp only [col, if_neg huS, if_pos hvS, if_neg hwS]
              rcases hcutS v hvS u huS huv.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · dsimp only [exitCol]; rw [if_pos rfl]; exact (hq1_av w hwS huw).symm
              · dsimp only [exitCol]; rw [if_neg h12.symm, if_pos rfl]; exact (hq2_av w hwS huw).symm
              · dsimp only [exitCol]; rw [if_neg h13.symm, if_neg h23.symm]; exact (hq3_av w hwS huw).symm
          · by_cases hwS : w ∈ S
            · simp only [col, if_neg huS, if_neg hvS, if_pos hwS]
              rcases hcutS w hwS u huS huw.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · dsimp only [exitCol]; rw [if_pos rfl]; exact hq1_av v hvS huv
              · dsimp only [exitCol]; rw [if_neg h12.symm, if_pos rfl]; exact hq2_av v hvS huv
              · dsimp only [exitCol]; rw [if_neg h13.symm, if_neg h23.symm]; exact hq3_av v hvS huv
            · simp only [col, if_neg huS, if_neg hvS, if_neg hwS]
              exact hinj_out u huS v hvS w hwS huv huw hvw

private lemma gadget_c4_free (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (v0 v1 v2 v3 a b c d : Fin 12)
    (h02 : v0 ≠ v2) (h13 : v1 ≠ v3)
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3) (h30 : G.Adj v3 v0)
    (hN0 : ∀ x, G.Adj v0 x ↔ x = v1 ∨ x = v3 ∨ x = a)
    (hN1 : ∀ x, G.Adj v1 x ↔ x = v0 ∨ x = v2 ∨ x = b)
    (hN2 : ∀ x, G.Adj v2 x ↔ x = v1 ∨ x = v3 ∨ x = c)
    (hN3 : ∀ x, G.Adj v3 x ↔ x = v0 ∨ x = v2 ∨ x = d)
    (haS : a ∉ ({v0, v1, v2, v3} : Finset (Fin 12)))
    (hbS : b ∉ ({v0, v1, v2, v3} : Finset (Fin 12)))
    (hcS : c ∉ ({v0, v1, v2, v3} : Finset (Fin 12)))
    (hdS : d ∉ ({v0, v1, v2, v3} : Finset (Fin 12)))
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hnoab : ¬ G.Adj a b) (hnocd : ¬ G.Adj c d) :
    TaitColorable G := by
  let S : Finset (Fin 12) := {v0, v1, v2, v3}
  have hScard : S.card = 4 := by
    simp only [S, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
      Finset.card_singleton, not_or, h01.ne, h02, h30.ne.symm, h12.ne, h13, h23.ne,
      not_false_eq_true, and_self]
  have hSc : Sᶜ.card = 8 := by rw [Finset.card_compl, Fintype.card_fin, hScard]
  have hcut : ∀ u ∈ S, ∀ v ∉ S, G.Adj u v →
      (u = v0 ∧ v = a) ∨ (u = v1 ∧ v = b) ∨ (u = v2 ∧ v = c) ∨ (u = v3 ∧ v = d) := by
    intro u hu v hv huv
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · rcases (hN0 v).mp huv with rfl | rfl | rfl
      · exact absurd (by simp [S]) hv
      · exact absurd (by simp [S]) hv
      · exact Or.inl ⟨rfl, rfl⟩
    · rcases (hN1 v).mp huv with rfl | rfl | rfl
      · exact absurd (by simp [S]) hv
      · exact absurd (by simp [S]) hv
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rcases (hN2 v).mp huv with rfl | rfl | rfl
      · exact absurd (by simp [S]) hv
      · exact absurd (by simp [S]) hv
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · rcases (hN3 v).mp huv with rfl | rfl | rfl
      · exact absurd (by simp [S]) hv
      · exact absurd (by simp [S]) hv
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  obtain ⟨colOut, α, β, hsym_out, hinj_out, ha_av, hb_av, hc_av, hd_av⟩ :=
    delete_add2_colors G hdeg S hSc v0 v1 v2 v3 a b c d
      (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
      haS hbS hcS hdS hab hac had hbc hbd hcd hnoab hnocd
      ((hN0 a).mpr (Or.inr (Or.inr rfl))) ((hN1 b).mpr (Or.inr (Or.inr rfl)))
      ((hN2 c).mpr (Or.inr (Or.inr rfl))) ((hN3 d).mpr (Or.inr (Or.inr rfl))) hcut
  let eqP (u v x y : Fin 12) : Prop := (u = x ∧ v = y) ∨ (u = y ∧ v = x)
  let exitCol (u : Fin 12) : Fin 3 := if u = v0 ∨ u = v1 then α else β
  let innerCol (u v : Fin 12) : Fin 3 :=
    if α = β then
      if eqP u v v0 v1 ∨ eqP u v v2 v3 then α + 1 else α + 2
    else
      if eqP u v v0 v1 then β
      else if eqP u v v2 v3 then α
      else -(α + β)
  let col (u v : Fin 12) : Fin 3 :=
    if u ∈ S then
      if v ∈ S then innerCol u v else exitCol u
    else
      if v ∈ S then exitCol v else colOut u v
  have hinner_sym : ∀ u v, innerCol u v = innerCol v u := fun u v => by
    have hc (x y : Fin 12) : eqP u v x y ↔ eqP v u x y :=
      ⟨fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩),
       fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩
    dsimp only [innerCol]
    by_cases hαβ : α = β
    · rw [if_pos hαβ, if_pos hαβ]
      exact if_congr (or_congr (hc v0 v1) (hc v2 v3)) rfl rfl
    · rw [if_neg hαβ, if_neg hαβ]
      exact if_congr (hc v0 v1) rfl (if_congr (hc v2 v3) rfl rfl)
  have hcol_sym : ∀ u v, col u v = col v u := by
    intro u v; dsimp only [col]
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · rw [if_pos hu, if_pos hv, if_pos hv, if_pos hu]; exact hinner_sym u v
    · rw [if_pos hu, if_neg hv, if_neg hv, if_pos hu]
    · rw [if_neg hu, if_pos hv, if_pos hv, if_neg hu]
    · rw [if_neg hu, if_neg hv, if_neg hv, if_neg hu]; exact hsym_out u v
  have hv0S : v0 ∈ S := by simp [S]
  have hv1S : v1 ∈ S := by simp [S]
  have hv2S : v2 ∈ S := by simp [S]
  have hv3S : v3 ∈ S := by simp [S]
  have ha_notS : a ∉ S := haS
  have hb_notS : b ∉ S := hbS
  have hc_notS : c ∉ S := hcS
  have hd_notS : d ∉ S := hdS
  have hc_0a : col v0 a = α := by
    dsimp only [col, exitCol]; rw [if_pos hv0S, if_neg ha_notS, if_pos (Or.inl rfl)]
  have hc_1b : col v1 b = α := by
    dsimp only [col, exitCol]; rw [if_pos hv1S, if_neg hb_notS, if_pos (Or.inr rfl)]
  have hc_2c : col v2 c = β := by
    dsimp only [col, exitCol]; rw [if_pos hv2S, if_neg hc_notS, if_neg (fun h => h.elim h02.symm h12.ne.symm)]
  have hc_3d : col v3 d = β := by
    dsimp only [col, exitCol]; rw [if_pos hv3S, if_neg hd_notS, if_neg (fun h => h.elim h30.ne h13.symm)]
  have hno_12_01 : ¬ eqP v1 v2 v0 v1 := not_eqP (Or.inl h01.ne.symm) (Or.inr h02.symm)
  have hno_12_23 : ¬ eqP v1 v2 v2 v3 := not_eqP (Or.inl h12.ne) (Or.inl h13)
  have hno_30_01 : ¬ eqP v3 v0 v0 v1 := not_eqP (Or.inl h30.ne) (Or.inl h13.symm)
  have hno_30_23 : ¬ eqP v3 v0 v2 v3 := not_eqP (Or.inl h23.ne.symm) (Or.inr h02)
  have hno_23_01 : ¬ eqP v2 v3 v0 v1 := not_eqP (Or.inl h02.symm) (Or.inl h12.ne.symm)
  apply tait_of_sym_col G col hcol_sym
  intro u v w huv huw hvw
  by_cases huS : u ∈ S
  · by_cases hαβ : α = β
    · have hoth := fin3_other_two α
      have hc_01 : col v0 v1 = α + 1 := by
        dsimp only [col, innerCol]; rw [if_pos hv0S, if_pos hv1S, if_pos hαβ, if_pos (Or.inl (Or.inl ⟨rfl, rfl⟩))]
      have hc_23 : col v2 v3 = α + 1 := by
        dsimp only [col, innerCol]; rw [if_pos hv2S, if_pos hv3S, if_pos hαβ, if_pos (Or.inr (Or.inl ⟨rfl, rfl⟩))]
      have hc_12 : col v1 v2 = α + 2 := by
        dsimp only [col, innerCol]; rw [if_pos hv1S, if_pos hv2S, if_pos hαβ, if_neg (fun h => h.elim hno_12_01 hno_12_23)]
      have hc_30 : col v3 v0 = α + 2 := by
        dsimp only [col, innerCol]; rw [if_pos hv3S, if_pos hv0S, if_pos hαβ, if_neg (fun h => h.elim hno_30_01 hno_30_23)]
      have hc_2c' : col v2 c = α := hc_2c.trans hαβ.symm
      have hc_3d' : col v3 d = α := hc_3d.trans hαβ.symm
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at huS
      rcases huS with rfl | rfl | rfl | rfl
      · exact vertex_col_inj G col hN0 hc_01 ((hcol_sym _ _).trans hc_30) hc_0a hoth.2.2 hoth.1.symm hoth.2.1.symm v w huv huw hvw
      · exact vertex_col_inj G col hN1 ((hcol_sym _ _).trans hc_01) hc_12 hc_1b hoth.2.2 hoth.1.symm hoth.2.1.symm v w huv huw hvw
      · exact vertex_col_inj G col hN2 ((hcol_sym _ _).trans hc_12) hc_23 hc_2c' hoth.2.2.symm hoth.2.1.symm hoth.1.symm v w huv huw hvw
      · exact vertex_col_inj G col hN3 hc_30 ((hcol_sym _ _).trans hc_23) hc_3d' hoth.2.2.symm hoth.2.1.symm hoth.1.symm v w huv huw hvw
    · have h3 := fin3_third α β hαβ
      have hc_01 : col v0 v1 = β := by
        dsimp only [col, innerCol]; rw [if_pos hv0S, if_pos hv1S, if_neg hαβ, if_pos (Or.inl ⟨rfl, rfl⟩)]
      have hc_23 : col v2 v3 = α := by
        dsimp only [col, innerCol]; rw [if_pos hv2S, if_pos hv3S, if_neg hαβ, if_neg hno_23_01, if_pos (Or.inl ⟨rfl, rfl⟩)]
      have hc_12 : col v1 v2 = -(α + β) := by
        dsimp only [col, innerCol]; rw [if_pos hv1S, if_pos hv2S, if_neg hαβ, if_neg hno_12_01, if_neg hno_12_23]
      have hc_30 : col v3 v0 = -(α + β) := by
        dsimp only [col, innerCol]; rw [if_pos hv3S, if_pos hv0S, if_neg hαβ, if_neg hno_30_01, if_neg hno_30_23]
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at huS
      rcases huS with rfl | rfl | rfl | rfl
      · exact vertex_col_inj G col hN0 hc_01 ((hcol_sym _ _).trans hc_30) hc_0a h3.2.symm (Ne.symm hαβ) h3.1 v w huv huw hvw
      · exact vertex_col_inj G col hN1 ((hcol_sym _ _).trans hc_01) hc_12 hc_1b h3.2.symm (Ne.symm hαβ) h3.1 v w huv huw hvw
      · exact vertex_col_inj G col hN2 ((hcol_sym _ _).trans hc_12) hc_23 hc_2c h3.1 h3.2 hαβ v w huv huw hvw
      · exact vertex_col_inj G col hN3 hc_30 ((hcol_sym _ _).trans hc_23) hc_3d h3.1 h3.2 hαβ v w huv huw hvw
  · by_cases hvS : v ∈ S
    · by_cases hwS : w ∈ S
      · exfalso
        rcases hcut v hvS u huS huv.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hcut w hwS u huS huw.symm with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
        · exact hvw rfl
        · exact hab h2
        · exact hac h2
        · exact had h2
        · exact hab h2.symm
        · exact hvw rfl
        · exact hbc h2
        · exact hbd h2
        · exact hac h2.symm
        · exact hbc h2.symm
        · exact hvw rfl
        · exact hcd h2
        · exact had h2.symm
        · exact hbd h2.symm
        · exact hcd h2.symm
        · exact hvw rfl
      · simp only [col, if_neg huS, if_pos hvS, if_neg hwS]
        rcases hcut v hvS u huS huv.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · dsimp only [exitCol]; rw [if_pos (Or.inl rfl)]; exact (ha_av w hwS huw).symm
        · dsimp only [exitCol]; rw [if_pos (Or.inr rfl)]; exact (hb_av w hwS huw).symm
        · dsimp only [exitCol]; rw [if_neg (fun h => h.elim h02.symm h12.ne.symm)]; exact (hc_av w hwS huw).symm
        · dsimp only [exitCol]; rw [if_neg (fun h => h.elim h30.ne h13.symm)]; exact (hd_av w hwS huw).symm
    · by_cases hwS : w ∈ S
      · simp only [col, if_neg huS, if_neg hvS, if_pos hwS]
        rcases hcut w hwS u huS huw.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · dsimp only [exitCol]; rw [if_pos (Or.inl rfl)]; exact ha_av v hvS huv
        · dsimp only [exitCol]; rw [if_pos (Or.inr rfl)]; exact hb_av v hvS huv
        · dsimp only [exitCol]; rw [if_neg (fun h => h.elim h02.symm h12.ne.symm)]; exact hc_av v hvS huv
        · dsimp only [exitCol]; rw [if_neg (fun h => h.elim h30.ne h13.symm)]; exact hd_av v hvS huv
      · simp only [col, if_neg huS, if_neg hvS, if_neg hwS]
        exact hinj_out u huS v hvS w hwS huv huw hvw

private lemma gadget_q3_minus_v (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : ∀ v, G.degree v = 3) (htri : G.CliqueFree 3)
    (v0 v1 v2 v3 a b c d : Fin 12)
    (h02 : v0 ≠ v2) (h13 : v1 ≠ v3)
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3) (h30 : G.Adj v3 v0)
    (hN0 : ∀ x, G.Adj v0 x ↔ x = v1 ∨ x = v3 ∨ x = a)
    (hN1 : ∀ x, G.Adj v1 x ↔ x = v0 ∨ x = v2 ∨ x = b)
    (hN2 : ∀ x, G.Adj v2 x ↔ x = v1 ∨ x = v3 ∨ x = c)
    (hN3 : ∀ x, G.Adj v3 x ↔ x = v0 ∨ x = v2 ∨ x = d)
    (haS : a ∉ ({v0, v1, v2, v3} : Finset (Fin 12)))
    (hbS : b ∉ ({v0, v1, v2, v3} : Finset (Fin 12)))
    (hcS : c ∉ ({v0, v1, v2, v3} : Finset (Fin 12)))
    (hdS : d ∉ ({v0, v1, v2, v3} : Finset (Fin 12)))
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hAdj_ab : G.Adj a b) (hAdj_ad : G.Adj a d) :
    TaitColorable G := by
  have h0a : G.Adj v0 a := (hN0 a).mpr (Or.inr (Or.inr rfl))
  have h1b : G.Adj v1 b := (hN1 b).mpr (Or.inr (Or.inr rfl))
  have h2c : G.Adj v2 c := (hN2 c).mpr (Or.inr (Or.inr rfl))
  have h3d : G.Adj v3 d := (hN3 d).mpr (Or.inr (Or.inr rfl))
  have hNa : ∀ x, G.Adj a x ↔ x = v0 ∨ x = b ∨ x = d := by
    have hcard : (G.neighborFinset a).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdeg a]
    have h0b : v0 ≠ b := fun h => hbS (by simp [h])
    have h0d : v0 ≠ d := fun h => hdS (by simp [h])
    have hsub : ({v0, b, d} : Finset (Fin 12)) ⊆ G.neighborFinset a := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr h0a.symm
      · exact (G.mem_neighborFinset _ _).mpr hAdj_ab
      · exact (G.mem_neighborFinset _ _).mpr hAdj_ad
    have heq : ({v0, b, d} : Finset (Fin 12)) = G.neighborFinset a :=
      Finset.eq_of_subset_of_card_le hsub (by simp [hcard, h0b, h0d, hbd])
    intro x; rw [← G.mem_neighborFinset, ← heq]; simp
  have h1a : v1 ≠ a := fun h => haS (by simp [h])
  have h3a : v3 ≠ a := fun h => haS (by simp [h])
  obtain ⟨x, hx1, hxa, hbx, hNb⟩ := third_neighbor G hdeg h1a h1b.symm hAdj_ab.symm
  obtain ⟨y, hy3, hya, hdy, hNd⟩ := third_neighbor G hdeg h3a h3d.symm hAdj_ad.symm
  let H : Finset (Fin 12) := {v0, v1, v2, v3, a, b, d}
  have hHcard : H.card = 7 := by
    have hne : ∀ (u w : Fin 12), u ∉ ({v0, v1, v2, v3} : Finset (Fin 12)) →
        w ∈ ({v0, v1, v2, v3} : Finset (Fin 12)) → w ≠ u := fun _ _ hu hw h => hu (h ▸ hw)
    simp only [H, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
      Finset.card_singleton, not_or, h01.ne, h02, h30.ne.symm, h12.ne, h13, h23.ne,
      hne a v0 haS (by simp), hne a v1 haS (by simp), hne a v2 haS (by simp), hne a v3 haS (by simp),
      hne b v0 hbS (by simp), hne b v1 hbS (by simp), hne b v2 hbS (by simp), hne b v3 hbS (by simp),
      hne d v0 hdS (by simp), hne d v1 hdS (by simp), hne d v2 hdS (by simp), hne d v3 hdS (by simp),
      hab, had, hbd, not_false_eq_true, and_self]
  have hc_notH : c ∉ H := by
    simp only [H, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => hcS (by simp [h]), fun h => hcS (by simp [h]), fun h => hcS (by simp [h]),
      fun h => hcS (by simp [h]), hac.symm, hbc.symm, hcd⟩
  have hx_notH : x ∉ H := by
    simp only [H, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => by subst h; exact not_triangle htri h01 hbx.symm h1b, hx1,
      fun h => by subst h; exact not_triangle htri h12.symm hbx.symm h1b,
      fun h => by
        subst h
        rcases (hN3 b).mp hbx.symm with h1 | h2 | h3
        · exact hbS (by simp [h1])
        · exact hbS (by simp [h2])
        · exact hbd h3,
      hxa, hbx.ne.symm, fun h => by subst h; exact not_triangle htri hAdj_ab hAdj_ad hbx⟩
  have hy_notH : y ∉ H := by
    simp only [H, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => by subst h; exact not_triangle htri h30.symm hdy.symm h3d,
      fun h => by
        subst h
        rcases (hN1 d).mp hdy.symm with h1 | h2 | h3
        · exact hdS (by simp [h1])
        · exact hdS (by simp [h2])
        · exact hbd h3.symm,
      fun h => by subst h; exact not_triangle htri h23 hdy.symm h3d, hy3,
      hya, fun h => by subst h; exact not_triangle htri hAdj_ad hAdj_ab hdy, hdy.ne.symm⟩
  have hcutH : ∀ u ∈ H, ∀ v ∉ H, G.Adj u v → (u = v2 ∧ v = c) ∨ (u = b ∧ v = x) ∨ (u = d ∧ v = y) := by
    intro u hu v hv huv
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso; rcases (hN0 v).mp huv with rfl | rfl | rfl <;> exact hv (by simp [H])
    · exfalso; rcases (hN1 v).mp huv with rfl | rfl | rfl <;> exact hv (by simp [H])
    · rcases (hN2 v).mp huv with rfl | rfl | rfl
      · exact absurd (by simp [H]) hv
      · exact absurd (by simp [H]) hv
      · exact Or.inl ⟨rfl, rfl⟩
    · exfalso; rcases (hN3 v).mp huv with rfl | rfl | rfl <;> exact hv (by simp [H])
    · exfalso; rcases (hNa v).mp huv with rfl | rfl | rfl <;> exact hv (by simp [H])
    · rcases (hNb v).mp huv with rfl | rfl | rfl
      · exact absurd (by simp [H]) hv
      · exact absurd (by simp [H]) hv
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rcases (hNd v).mp huv with rfl | rfl | rfl
      · exact absurd (by simp [H]) hv
      · exact absurd (by simp [H]) hv
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  -- No two of {c, x, y} can be equal!
  have no_two_eq : ∀ (s : Fin 12) (hs : s ∉ H),
      (s = c ∧ s = x) ∨ (s = c ∧ s = y) ∨ (s = x ∧ s = y) → False := by
    intro s hs hpair
    let R8 : Finset (Fin 12) := insert s H
    have hR8c : R8.card = 8 := by rw [Finset.card_insert_of_notMem hs, hHcard]
    have hR8cc : R8ᶜ.card = 4 := by rw [Finset.card_compl, Fintype.card_fin, hR8c]
    have hcut_le2 : ∑ w ∈ R8, (G.neighborFinset w ∩ R8ᶜ).card ≤ 2 := by
      -- At most 1 vertex in H has an edge to R8ᶜ (the 3rd exit), and s has at most 1 edge to R8ᶜ!
      have hnb_out_zero : ∀ w ∈ H, w ≠ v2 → w ≠ b → w ≠ d → (G.neighborFinset w ∩ R8ᶜ).card = 0 := by
        intro w hw hw2 hwb hwd
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro z hz
        have hwz : G.Adj w z := (G.mem_neighborFinset w z).mp (Finset.mem_inter.mp hz).1
        have hzout : z ∉ R8 := Finset.mem_compl.mp (Finset.mem_inter.mp hz).2
        have hzH : z ∉ H := fun h => hzout (Finset.mem_insert_of_mem h)
        rcases hcutH w hw z hzH hwz with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hw2 rfl
        · exact hwb rfl
        · exact hwd rfl
      have hex_le1 : ∀ (p q : Fin 12), (∀ z, z ∉ H → G.Adj p z → z = q) →
          (G.neighborFinset p ∩ R8ᶜ).card ≤ if q = s then 0 else 1 := by
        intro p q hq_only
        split_ifs with hqs
        · subst hqs
          apply Nat.le_of_eq
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro z hz
          have hpz : G.Adj p z := (G.mem_neighborFinset p z).mp (Finset.mem_inter.mp hz).1
          have hzout : z ∉ R8 := Finset.mem_compl.mp (Finset.mem_inter.mp hz).2
          have hzH : z ∉ H := fun h => hzout (Finset.mem_insert_of_mem h)
          exact hzout (hq_only z hzH hpz ▸ Finset.mem_insert_self q H)
        · have hsub : G.neighborFinset p ∩ R8ᶜ ⊆ {q} := by
            intro z hz
            have hpz : G.Adj p z := (G.mem_neighborFinset p z).mp (Finset.mem_inter.mp hz).1
            have hzout : z ∉ R8 := Finset.mem_compl.mp (Finset.mem_inter.mp hz).2
            have hzH : z ∉ H := fun h => hzout (Finset.mem_insert_of_mem h)
            exact Finset.mem_singleton.mpr (hq_only z hzH hpz)
          exact (Finset.card_le_card hsub).trans (by simp)
      have hv2_le := hex_le1 v2 c (fun z hz h => by
        rcases (hN2 z).mp h with rfl | rfl | rfl
        · exact absurd (by simp [H]) hz
        · exact absurd (by simp [H]) hz
        · rfl)
      have hb_le := hex_le1 b x (fun z hz h => by
        rcases (hNb z).mp h with rfl | rfl | rfl
        · exact absurd (by simp [H]) hz
        · exact absurd (by simp [H]) hz
        · rfl)
      have hd_le := hex_le1 d y (fun z hz h => by
        rcases (hNd z).mp h with rfl | rfl | rfl
        · exact absurd (by simp [H]) hz
        · exact absurd (by simp [H]) hz
        · rfl)
      have hs_le1 : (G.neighborFinset s ∩ R8ᶜ).card ≤ 1 := by
        have hs_two : ∃ p1 p2 : Fin 12, p1 ≠ p2 ∧ p1 ∈ H ∧ p2 ∈ H ∧ G.Adj s p1 ∧ G.Adj s p2 := by
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨v2, b, fun h => hbS (by simp [h]), by simp [H], by simp [H], h2c.symm, hbx.symm⟩
          · exact ⟨v2, d, fun h => hdS (by simp [h]), by simp [H], by simp [H], h2c.symm, hdy.symm⟩
          · exact ⟨b, d, hbd, by simp [H], by simp [H], hbx.symm, hdy.symm⟩
        obtain ⟨p1, p2, hp12, hp1H, hp2H, hsp1, hsp2⟩ := hs_two
        have hsub : G.neighborFinset s ∩ R8ᶜ ⊆ ((G.neighborFinset s).erase p1).erase p2 := by
          intro z hz
          have hsz : G.Adj s z := (G.mem_neighborFinset s z).mp (Finset.mem_inter.mp hz).1
          have hzout : z ∉ R8 := Finset.mem_compl.mp (Finset.mem_inter.mp hz).2
          exact Finset.mem_erase.mpr ⟨fun h => hzout (Finset.mem_insert_of_mem (h ▸ hp2H)),
            Finset.mem_erase.mpr ⟨fun h => hzout (Finset.mem_insert_of_mem (h ▸ hp1H)),
              (G.mem_neighborFinset s z).mpr hsz⟩⟩
        have hle := Finset.card_le_card hsub
        have hmp2 : p2 ∈ (G.neighborFinset s).erase p1 :=
          Finset.mem_erase.mpr ⟨hp12.symm, (G.mem_neighborFinset s p2).mpr hsp2⟩
        rw [Finset.card_erase_of_mem hmp2, Finset.card_erase_of_mem ((G.mem_neighborFinset s p1).mpr hsp1),
          G.card_neighborFinset_eq_degree, hdeg s] at hle
        exact hle
      have hH_sum : ∑ w ∈ H, (G.neighborFinset w ∩ R8ᶜ).card =
          (G.neighborFinset v2 ∩ R8ᶜ).card + (G.neighborFinset b ∩ R8ᶜ).card +
          (G.neighborFinset d ∩ R8ᶜ).card := by
        have hsub3 : ({v2, b, d} : Finset (Fin 12)) ⊆ H := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> simp [H]
        rw [← Finset.sum_subset hsub3 (fun w hw hnot => hnb_out_zero w hw
          (fun h => hnot (by simp [h])) (fun h => hnot (by simp [h])) (fun h => hnot (by simp [h])))]
        have hv2b : v2 ≠ b := fun h => hbS (by simp [h])
        have hv2d : v2 ≠ d := fun h => hdS (by simp [h])
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, not_or,
          hv2b, hv2d, hbd, not_false_eq_true, and_self, Finset.sum_singleton]
        ring
      rw [Finset.sum_insert hs, hH_sum]
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [if_pos rfl] at hv2_le hb_le; split_ifs at hd_le <;> omega
      · rw [if_pos rfl] at hv2_le hd_le; split_ifs at hb_le <;> omega
      · rw [if_pos rfl] at hb_le hd_le; split_ifs at hv2_le <;> omega
    have hid := cut_sum_identity G hdeg R8
    rw [hR8cc] at hid
    exact no_4set_ge_10 G htri R8ᶜ hR8cc (by omega)
  have hcx : c ≠ x := fun h => no_two_eq c hc_notH (Or.inl ⟨rfl, h⟩)
  have hcy : c ≠ y := fun h => no_two_eq c hc_notH (Or.inr (Or.inl ⟨rfl, h⟩))
  have hxy : x ≠ y := fun h => no_two_eq x hx_notH (Or.inr (Or.inr ⟨rfl, h⟩))
  have hHc_card : Hᶜ.card = 5 := by rw [Finset.card_compl, Fintype.card_fin, hHcard]
  obtain ⟨colOut, α, β, γ, hαβ, hαγ, hβγ, hsym_out, hinj_out, hc_av, hx_av, hy_av⟩ :=
    contract3_colors G hdeg cubic6_tait H hHc_card v2 b d c x y
      hc_notH hx_notH hy_notH hcx hcy hxy h2c hbx hdy
      (by simp [H]) (by simp [H]) (by simp [H]) hcutH
  let eqP (u v p q : Fin 12) : Prop := (u = p ∧ v = q) ∨ (u = q ∧ v = p)
  let innerCol (u v : Fin 12) : Fin 3 :=
    if eqP u v v0 a ∨ eqP u v v1 b ∨ eqP u v v3 d then α
    else if eqP u v v0 v3 ∨ eqP u v v1 v2 ∨ eqP u v a d then β
    else γ
  let exitCol (u : Fin 12) : Fin 3 :=
    if u = v2 then α else if u = b then β else γ
  let col (u v : Fin 12) : Fin 3 :=
    if u ∈ H then
      if v ∈ H then innerCol u v else exitCol u
    else
      if v ∈ H then exitCol v else colOut u v
  have hinner_sym : ∀ u v, innerCol u v = innerCol v u := fun u v => by
    have hc (x y : Fin 12) : eqP u v x y ↔ eqP v u x y :=
      ⟨fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩),
       fun h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩
    dsimp only [innerCol]
    exact if_congr (or_congr (hc v0 a) (or_congr (hc v1 b) (hc v3 d))) rfl
      (if_congr (or_congr (hc v0 v3) (or_congr (hc v1 v2) (hc a d))) rfl rfl)
  have hcol_sym : ∀ u v, col u v = col v u := by
    intro u v; dsimp only [col]
    by_cases hu : u ∈ H <;> by_cases hv : v ∈ H
    · rw [if_pos hu, if_pos hv, if_pos hv, if_pos hu]; exact hinner_sym u v
    · rw [if_pos hu, if_neg hv, if_neg hv, if_pos hu]
    · rw [if_neg hu, if_pos hv, if_pos hv, if_neg hu]
    · rw [if_neg hu, if_neg hv, if_neg hv, if_neg hu]; exact hsym_out u v
  have hneS : ∀ (u w : Fin 12), u ∉ ({v0, v1, v2, v3} : Finset (Fin 12)) →
      w ∈ ({v0, v1, v2, v3} : Finset (Fin 12)) → w ≠ u := fun _ _ hu hw h => hu (h ▸ hw)
  have h0a' : v0 ≠ a := hneS a v0 haS (by simp)
  have h1a' : v1 ≠ a := hneS a v1 haS (by simp)
  have h2a' : v2 ≠ a := hneS a v2 haS (by simp)
  have h3a' : v3 ≠ a := hneS a v3 haS (by simp)
  have h0b' : v0 ≠ b := hneS b v0 hbS (by simp)
  have h1b' : v1 ≠ b := hneS b v1 hbS (by simp)
  have h2b' : v2 ≠ b := hneS b v2 hbS (by simp)
  have h3b' : v3 ≠ b := hneS b v3 hbS (by simp)
  have h0d' : v0 ≠ d := hneS d v0 hdS (by simp)
  have h1d' : v1 ≠ d := hneS d v1 hdS (by simp)
  have h2d' : v2 ≠ d := hneS d v2 hdS (by simp)
  have h3d' : v3 ≠ d := hneS d v3 hdS (by simp)
  have hv0H : v0 ∈ H := by simp [H]
  have hv1H : v1 ∈ H := by simp [H]
  have hv2H : v2 ∈ H := by simp [H]
  have hv3H : v3 ∈ H := by simp [H]
  have haH : a ∈ H := by simp [H]
  have hbH : b ∈ H := by simp [H]
  have hdH : d ∈ H := by simp [H]
  have hc_0a : col v0 a = α := by
    dsimp only [col, innerCol]; rw [if_pos hv0H, if_pos haH, if_pos (Or.inl (Or.inl ⟨rfl, rfl⟩))]
  have hc_1b : col v1 b = α := by
    dsimp only [col, innerCol]; rw [if_pos hv1H, if_pos hbH, if_pos (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))]
  have hc_3d : col v3 d = α := by
    dsimp only [col, innerCol]; rw [if_pos hv3H, if_pos hdH, if_pos (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))]
  have hc_03 : col v0 v3 = β := by
    dsimp only [col, innerCol]; rw [if_pos hv0H, if_pos hv3H]
    rw [if_neg (by
      rintro (h | h | h)
      · exact not_eqP (Or.inr h3a') (Or.inl h0a') h
      · exact not_eqP (Or.inl h01.ne) (Or.inl h0b') h
      · exact not_eqP (Or.inl h30.ne.symm) (Or.inl h0d') h)]
    rw [if_pos (Or.inl (Or.inl ⟨rfl, rfl⟩))]
  have hc_12 : col v1 v2 = β := by
    dsimp only [col, innerCol]; rw [if_pos hv1H, if_pos hv2H]
    rw [if_neg (by
      rintro (h | h | h)
      · exact not_eqP (Or.inl h01.ne.symm) (Or.inl h1a') h
      · exact not_eqP (Or.inr h2b') (Or.inl h1b') h
      · exact not_eqP (Or.inl h13) (Or.inl h1d') h)]
    rw [if_pos (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))]
  have hc_ad : col a d = β := by
    dsimp only [col, innerCol]; rw [if_pos haH, if_pos hdH]
    rw [if_neg (by
      rintro (h | h | h)
      · exact not_eqP (Or.inl h0a'.symm) (Or.inr h0d'.symm) h
      · exact not_eqP (Or.inl h1a'.symm) (Or.inl hab) h
      · exact not_eqP (Or.inl h3a'.symm) (Or.inl had) h)]
    rw [if_pos (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))]
  have hc_01 : col v0 v1 = γ := by
    dsimp only [col, innerCol]; rw [if_pos hv0H, if_pos hv1H]
    rw [if_neg (by
      rintro (h | h | h)
      · exact not_eqP (Or.inr h1a') (Or.inl h0a') h
      · exact not_eqP (Or.inl h01.ne) (Or.inl h0b') h
      · exact not_eqP (Or.inl h30.ne.symm) (Or.inl h0d') h)]
    rw [if_neg (by
      rintro (h | h | h)
      · exact not_eqP (Or.inr h13) (Or.inl h30.ne.symm) h
      · exact not_eqP (Or.inl h01.ne) (Or.inl h02) h
      · exact not_eqP (Or.inl h0a') (Or.inl h0d') h)]
  have hc_23 : col v2 v3 = γ := by
    dsimp only [col, innerCol]; rw [if_pos hv2H, if_pos hv3H]
    rw [if_neg (by
      rintro (h | h | h)
      · exact not_eqP (Or.inl h02.symm) (Or.inl h2a') h
      · exact not_eqP (Or.inl h12.ne.symm) (Or.inl h2b') h
      · exact not_eqP (Or.inl h23.ne) (Or.inl h2d') h)]
    rw [if_neg (by
      rintro (h | h | h)
      · exact not_eqP (Or.inl h02.symm) (Or.inl h23.ne) h
      · exact not_eqP (Or.inl h12.ne.symm) (Or.inr h13.symm) h
      · exact not_eqP (Or.inl h2a') (Or.inl h2d') h)]
  have hc_ab : col a b = γ := by
    dsimp only [col, innerCol]; rw [if_pos haH, if_pos hbH]
    rw [if_neg (by
      rintro (h | h | h)
      · exact not_eqP (Or.inl h0a'.symm) (Or.inr h0b'.symm) h
      · exact not_eqP (Or.inl h1a'.symm) (Or.inl hab) h
      · exact not_eqP (Or.inl h3a'.symm) (Or.inl had) h)]
    rw [if_neg (by
      rintro (h | h | h)
      · exact not_eqP (Or.inl h0a'.symm) (Or.inl h3a'.symm) h
      · exact not_eqP (Or.inl h1a'.symm) (Or.inl h2a'.symm) h
      · exact not_eqP (Or.inr hbd) (Or.inl had) h)]
  have hc_2c : col v2 c = α := by
    dsimp only [col, exitCol]; rw [if_pos hv2H, if_neg hc_notH, if_pos rfl]
  have hc_bx : col b x = β := by
    dsimp only [col, exitCol]; rw [if_pos hbH, if_neg hx_notH, if_neg h2b'.symm, if_pos rfl]
  have hc_dy : col d y = γ := by
    dsimp only [col, exitCol]; rw [if_pos hdH, if_neg hy_notH, if_neg h2d'.symm, if_neg hbd.symm]
  apply tait_of_sym_col G col hcol_sym
  intro u v w huv huw hvw
  by_cases huH : u ∈ H
  · simp only [H, Finset.mem_insert, Finset.mem_singleton] at huH
    rcases huH with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact vertex_col_inj G col hN0 hc_01 hc_03 hc_0a hβγ.symm hαγ.symm hαβ.symm v w huv huw hvw
    · exact vertex_col_inj G col hN1 ((hcol_sym _ _).trans hc_01) hc_12 hc_1b hβγ.symm hαγ.symm hαβ.symm v w huv huw hvw
    · exact vertex_col_inj G col hN2 ((hcol_sym _ _).trans hc_12) hc_23 hc_2c hβγ hαβ.symm hαγ.symm v w huv huw hvw
    · exact vertex_col_inj G col hN3 ((hcol_sym _ _).trans hc_03) ((hcol_sym _ _).trans hc_23) hc_3d hβγ hαβ.symm hαγ.symm v w huv huw hvw
    · exact vertex_col_inj G col hNa ((hcol_sym _ _).trans hc_0a) hc_ab hc_ad hαγ hαβ hβγ.symm v w huv huw hvw
    · exact vertex_col_inj G col hNb ((hcol_sym _ _).trans hc_1b) ((hcol_sym _ _).trans hc_ab) hc_bx hαγ hαβ hβγ.symm v w huv huw hvw
    · exact vertex_col_inj G col hNd ((hcol_sym _ _).trans hc_3d) ((hcol_sym _ _).trans hc_ad) hc_dy hαβ hαγ hβγ v w huv huw hvw
  · by_cases hvH : v ∈ H
    · by_cases hwH : w ∈ H
      · exfalso
        rcases hcutH v hvH u huH huv.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hcutH w hwH u huH huw.symm with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
        · exact hvw rfl
        · exact hcx h2
        · exact hcy h2
        · exact hcx h2.symm
        · exact hvw rfl
        · exact hxy h2
        · exact hcy h2.symm
        · exact hxy h2.symm
        · exact hvw rfl
      · simp only [col, if_neg huH, if_pos hvH, if_neg hwH]
        rcases hcutH v hvH u huH huv.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · dsimp only [exitCol]; rw [if_pos rfl]; exact (hc_av w hwH huw).symm
        · dsimp only [exitCol]; rw [if_neg h2b'.symm, if_pos rfl]; exact (hx_av w hwH huw).symm
        · dsimp only [exitCol]; rw [if_neg h2d'.symm, if_neg hbd.symm]; exact (hy_av w hwH huw).symm
    · by_cases hwH : w ∈ H
      · simp only [col, if_neg huH, if_neg hvH, if_pos hwH]
        rcases hcutH w hwH u huH huw.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · dsimp only [exitCol]; rw [if_pos rfl]; exact hc_av v hvH huv
        · dsimp only [exitCol]; rw [if_neg h2b'.symm, if_pos rfl]; exact hx_av v hvH huv
        · dsimp only [exitCol]; rw [if_neg h2d'.symm, if_neg hbd.symm]; exact hy_av v hvH huv
      · simp only [col, if_neg huH, if_neg hvH, if_neg hwH]
        exact hinj_out u huH v hvH w hwH huv huw hvw

private lemma case_has_C4 (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : ∀ v, G.degree v = 3) (htri : G.CliqueFree 3)
    (v0 v1 v2 v3 : Fin 12) (h02 : v0 ≠ v2) (h13 : v1 ≠ v3)
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3) (h30 : G.Adj v3 v0) :
    TaitColorable G := by
  obtain ⟨a, ha1, ha3, h0a, hN0⟩ := third_neighbor G hdeg h13 h01 h30.symm
  obtain ⟨b, hb0, hb2, h1b, hN1⟩ := third_neighbor G hdeg h02 h01.symm h12
  obtain ⟨c, hc1, hc3, h2c, hN2⟩ := third_neighbor G hdeg h13 h12.symm h23
  obtain ⟨d, hd0, hd2, h3d, hN3⟩ := third_neighbor G hdeg h02 h30 h23.symm
  have haS : a ∉ ({v0, v1, v2, v3} : Finset (Fin 12)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h0a.ne.symm, ha1, fun h => not_triangle htri h01 (h ▸ h0a) h12, ha3⟩
  have hbS : b ∉ ({v0, v1, v2, v3} : Finset (Fin 12)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hb0, h1b.ne.symm, hb2, fun h => not_triangle htri h12 (h ▸ h1b) h23⟩
  have hcS : c ∉ ({v0, v1, v2, v3} : Finset (Fin 12)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => not_triangle htri h12.symm (h ▸ h2c) h01.symm, hc1, h2c.ne.symm, hc3⟩
  have hdS : d ∉ ({v0, v1, v2, v3} : Finset (Fin 12)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hd0, fun h => not_triangle htri h23.symm (h ▸ h3d) h12.symm, hd2, h3d.ne.symm⟩
  have hab : a ≠ b := fun h => by subst h; exact not_triangle htri h01 h0a h1b
  have hbc : b ≠ c := fun h => by subst h; exact not_triangle htri h12 h1b h2c
  have hcd : c ≠ d := fun h => by subst h; exact not_triangle htri h23 h2c h3d
  have had : a ≠ d := fun h => by subst h; exact not_triangle htri h30.symm h0a h3d
  have hS_rot1 : ({v0, v1, v2, v3} : Finset (Fin 12)) = {v1, v2, v3, v0} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
  have hS_rot2 : ({v0, v1, v2, v3} : Finset (Fin 12)) = {v2, v3, v0, v1} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
  have hS_rot3 : ({v0, v1, v2, v3} : Finset (Fin 12)) = {v3, v0, v1, v2} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
  by_cases hac : a = c
  · subst hac
    exact gadget_k23 G hconn hdeg htri v0 v2 v1 v3 a h02 h13 ha1.symm ha3.symm
      h01 h30.symm h0a h12.symm h23 h2c
  · by_cases hbd : b = d
    · subst hbd
      exact gadget_k23 G hconn hdeg htri v1 v3 v0 v2 b h13 h02 hb0.symm hb2.symm
        h01.symm h12 h1b h30 h23.symm h3d
    · by_cases hfree1 : ¬ G.Adj a b ∧ ¬ G.Adj c d
      · exact gadget_c4_free G hdeg v0 v1 v2 v3 a b c d h02 h13 h01 h12 h23 h30
          hN0 hN1 hN2 hN3 haS hbS hcS hdS hab hac had hbc hbd hcd hfree1.1 hfree1.2
      · by_cases hfree2 : ¬ G.Adj b c ∧ ¬ G.Adj d a
        · exact gadget_c4_free G hdeg v1 v2 v3 v0 b c d a h13 h02.symm h12 h23 h30 h01
            (fun x => (hN1 x).trans or3_swap) hN2 (fun x => (hN3 x).trans or3_swap) hN0
            (hS_rot1 ▸ hbS) (hS_rot1 ▸ hcS) (hS_rot1 ▸ hdS) (hS_rot1 ▸ haS)
            hbc hbd hab.symm hcd (Ne.symm hac) had.symm hfree2.1 hfree2.2
        · have h1 : G.Adj a b ∨ G.Adj c d := by
            by_contra h
            exact hfree1 ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩
          have h2 : G.Adj b c ∨ G.Adj d a := by
            by_contra h
            exact hfree2 ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩
          rcases h1 with hab_e | hcd_e <;> rcases h2 with hbc_e | hda_e
          · exact gadget_q3_minus_v G hconn hdeg htri v1 v2 v3 v0 b c d a h13 h02.symm h12 h23 h30 h01
              (fun x => (hN1 x).trans or3_swap) hN2 (fun x => (hN3 x).trans or3_swap) hN0
              (hS_rot1 ▸ hbS) (hS_rot1 ▸ hcS) (hS_rot1 ▸ hdS) (hS_rot1 ▸ haS)
              hbc hbd hab.symm hcd (Ne.symm hac) had.symm hbc_e hab_e.symm
          · exact gadget_q3_minus_v G hconn hdeg htri v0 v1 v2 v3 a b c d h02 h13 h01 h12 h23 h30
              hN0 hN1 hN2 hN3 haS hbS hcS hdS hab hac had hbc hbd hcd hab_e hda_e.symm
          · exact gadget_q3_minus_v G hconn hdeg htri v2 v3 v0 v1 c d a b h02.symm h13.symm h23 h30 h01 h12
              (fun x => (hN2 x).trans or3_swap) (fun x => (hN3 x).trans or3_swap)
              (fun x => (hN0 x).trans or3_swap) (fun x => (hN1 x).trans or3_swap)
              (hS_rot2 ▸ hcS) (hS_rot2 ▸ hdS) (hS_rot2 ▸ haS) (hS_rot2 ▸ hbS)
              hcd (Ne.symm hac) hbc.symm had.symm (Ne.symm hbd) hab hcd_e hbc_e.symm
          · exact gadget_q3_minus_v G hconn hdeg htri v3 v0 v1 v2 d a b c h13.symm h02 h30 h01 h12 h23
              hN3 (fun x => (hN0 x).trans or3_swap) hN1 (fun x => (hN2 x).trans or3_swap)
              (hS_rot3 ▸ hdS) (hS_rot3 ▸ haS) (hS_rot3 ▸ hbS) (hS_rot3 ▸ hcS)
              had.symm (Ne.symm hbd) hcd.symm hab hac hbc hda_e hcd_e.symm

end OMA.P_alon_tarsi_n12

theorem OMA.solution :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro n hn G _ hconn hdeg htri
  subst hn
  by_cases hC4 : ∃ a b c d : Fin 12, a ≠ c ∧ b ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
  · obtain ⟨a, b, c, d, hac, hbd, hab, hbc, hcd, hda⟩ := hC4
    exact OMA.P_alon_tarsi_n12.case_has_C4 G hconn hdeg htri a b c d hac hbd hab hbc hcd hda
  · refine OMA.P_alon_tarsi_n12.case_girth5 G hdeg htri ?_
    intro a b c d hac hbd hab hbc hcd hda
    exact hC4 ⟨a, b, c, d, hac, hbd, hab, hbc, hcd, hda⟩
