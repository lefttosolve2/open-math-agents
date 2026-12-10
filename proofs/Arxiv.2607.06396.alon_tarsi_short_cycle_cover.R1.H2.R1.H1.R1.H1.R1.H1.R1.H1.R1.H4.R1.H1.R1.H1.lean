import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1

namespace AlonTarsiSmallCubic

open Finset SimpleGraph

private lemma not_triangle {n : ℕ} {G : SimpleGraph (Fin n)} (htri : G.CliqueFree 3)
    {a b c : Fin n} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False :=
  htri {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

private lemma adj_comm_iff {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    G.Adj u v ↔ G.Adj v u :=
  G.adj_comm u v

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
  · subst hxa
    simp [ha]
  · have hiff : x ∈ s ↔ x ∈ s.erase a := by simp [Finset.mem_erase, hxa]
    rw [hiff, hb]
    simp [hxa]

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
  · subst hxa
    simp [ha]
  · have hiff : x ∈ s ↔ x ∈ s.erase a := by simp [Finset.mem_erase, hxa]
    rw [hiff, hbc_eq]
    simp [hxa]

private lemma perm_extend_step {n k : ℕ} (hk : k < n) (e : Fin n ≃ Fin n) (x : Fin n)
    (hx : ∀ i : Fin n, i.val < k → e i ≠ x) :
    ∃ e' : Fin n ≃ Fin n,
      (∀ i : Fin n, i.val < k → e' i = e i) ∧ e' ⟨k, hk⟩ = x := by
  let e' : Fin n ≃ Fin n := (Equiv.swap ⟨k, hk⟩ (e.symm x)).trans e
  refine ⟨e', ?_, ?_⟩
  · intro i hi
    have h1 : i ≠ ⟨k, hk⟩ := fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega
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

private def listGet {α : Type*} (d : α) : List α → ℕ → α
  | [], _ => d
  | a :: _, 0 => a
  | _ :: t, i + 1 => listGet d t i

private lemma listGet_mem_of_lt {α : Type*} (d : α) :
    ∀ (l : List α) (i : ℕ), i < l.length → listGet d l i ∈ l
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => by simp [listGet]
  | _ :: t, i + 1, hi => by
    simp only [listGet, List.mem_cons]
    exact Or.inr (listGet_mem_of_lt d t i (by simp at hi; omega))

private def AllDiff {α : Type*} : List α → Prop
  | [] => True
  | a :: t => (∀ y ∈ t, a ≠ y) ∧ AllDiff t

private lemma allDiff_get_inj {α : Type*} (d : α) :
    ∀ (l : List α), AllDiff l →
      ∀ i j : ℕ, i < l.length → j < l.length → listGet d l i = listGet d l j → i = j
  | [], _, _, _, hi, _, _ => by simp at hi
  | a :: t, ⟨ha, ht⟩, i, j, hi, hj, heq => by
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        exfalso
        exact ha _ (listGet_mem_of_lt d t j (by simp at hj; omega)) heq
    | succ i =>
      cases j with
      | zero =>
        exfalso
        exact ha _ (listGet_mem_of_lt d t i (by simp at hi; omega)) heq.symm
      | succ j =>
        congr 1
        exact allDiff_get_inj d t ht i j (by simp at hi; omega) (by simp at hj; omega) heq

private lemma fin_list_inj {k n : ℕ} (d : Fin n) (l : List (Fin n)) (hlen : l.length = k)
    (hpw : AllDiff l) :
    Function.Injective (fun i : Fin k => listGet d l i.val) := by
  intro i j hij
  exact Fin.ext (allDiff_get_inj d l hpw i.val j.val (by omega) (by omega) hij)

private lemma allDiff_append_singleton {α : Type*} {l : List α} {x : α}
    (hl : AllDiff l) (hx : ∀ y ∈ l, y ≠ x) :
    AllDiff (l ++ [x]) := by
  induction l with
  | nil => exact ⟨(fun _ h => nomatch h), trivial⟩
  | cons a t ih =>
    refine ⟨?_, ih hl.2 (fun y hy => hx y (by simp [hy]))⟩
    intro y hy
    change y ∈ t ++ [x] at hy
    rw [List.mem_append, List.mem_singleton] at hy
    rcases hy with hyt | rfl
    · exact hl.1 y hyt
    · exact hx a (by simp)

private lemma comap_degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin n ≃ Fin n) (v : Fin n) :
    (G.comap e).degree v = G.degree (e v) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hmap : ((G.comap e).neighborFinset v).map e.toEmbedding = G.neighborFinset (e v) := by
    ext w
    constructor
    · intro hw
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hw
      exact (G.mem_neighborFinset _ _).mpr ((G.comap e).mem_neighborFinset _ _ |>.mp ha)
    · intro hw
      refine Finset.mem_map.mpr ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      rw [SimpleGraph.mem_neighborFinset]
      change G.Adj (e v) (e (e.symm w))
      rw [e.apply_symm_apply]
      exact (G.mem_neighborFinset _ _).mp hw
  have hcard := congrArg Finset.card hmap
  rw [Finset.card_map] at hcard
  exact hcard

private lemma comap_cliqueFree {n : ℕ} (G : SimpleGraph (Fin n)) (e : Fin n ≃ Fin n)
    (htri : G.CliqueFree 3) : (G.comap e).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  exact not_triangle htri hab hac hbc

private lemma tait_of_comap {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin n ≃ Fin n)
    (h : ∃ c : Sym2 (Fin n) → Fin 3, ∀ v, Set.InjOn c ↑((G.comap e).incidenceFinset v)) :
    ∃ c : Sym2 (Fin n) → Fin 3, ∀ v, Set.InjOn c ↑(G.incidenceFinset v) := by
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
    (col : Fin n → Fin n → Fin 3)
    (hsym : ∀ u v, col u v = col v u)
    (hprop : ∀ u v w, G.Adj u v → G.Adj u w → v ≠ w → col u v ≠ col u w) :
    ∃ c : Sym2 (Fin n) → Fin 3, ∀ v, Set.InjOn c ↑(G.incidenceFinset v) := by
  let c : Sym2 (Fin n) → Fin 3 := Sym2.lift ⟨col, hsym⟩
  refine ⟨c, fun u x hx y hy hxy => ?_⟩
  rw [Finset.mem_coe, G.incidenceFinset_eq_filter, Finset.mem_filter] at hx hy
  have unpack : ∀ z : Sym2 (Fin n), z ∈ G.edgeFinset → u ∈ z →
      ∃ v, z = s(u, v) ∧ G.Adj u v := by
    intro z hz huz
    induction z using Sym2.ind with
    | h a b =>
      have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp hz
      rcases Sym2.mem_iff.mp huz with rfl | rfl
      · exact ⟨b, rfl, hab⟩
      · exact ⟨a, Sym2.eq_swap, hab.symm⟩
  obtain ⟨v, rfl, huv⟩ := unpack x hx.1 hx.2
  obtain ⟨w, rfl, huw⟩ := unpack y hy.1 hy.2
  change col u v = col u w at hxy
  by_contra hne
  have hvw : v ≠ w := fun h => hne (by subst h; rfl)
  exact hprop u v w huv huw hvw hxy

private lemma length_filter_eq_card_filter {α : Type*} [DecidableEq α] (p : α → Bool) :
    ∀ l : List α, l.Nodup → (l.filter p).length = (l.toFinset.filter (fun x => p x = true)).card
  | [], _ => by simp
  | a :: t, hnd => by
    obtain ⟨ha, hnd_t⟩ := List.nodup_cons.mp hnd
    have hat : a ∉ t.toFinset := by simpa using ha
    have ih := length_filter_eq_card_filter p t hnd_t
    by_cases hp : p a = true
    · have hnot : a ∉ t.toFinset.filter (fun x => p x = true) := by simp [hat]
      rw [List.filter_cons, if_pos hp, List.length_cons, List.toFinset_cons, Finset.filter_insert,
        if_pos hp, Finset.card_insert_of_notMem hnot, ih]
    · have hpf : p a = false := Bool.eq_false_iff.mpr hp
      rw [List.filter_cons, if_neg (by simp [hpf]), List.toFinset_cons, Finset.filter_insert,
        if_neg hp, ih]

private def degCount {n : ℕ} (adj : Fin n → Fin n → Bool) (u : Fin n) : ℕ :=
  ((List.finRange n).filter (fun v => adj u v)).length

private def allBool (f : Bool → Bool) : Bool := f false && f true

private lemma allBool_sound {f : Bool → Bool} (h : allBool f = true) (b : Bool) : f b = true := by
  have h' := (Bool.and_eq_true _ _).mp h
  cases b
  · exact h'.1
  · exact h'.2

private def allFin (n : ℕ) (f : Fin n → Bool) : Bool :=
  (List.finRange n).all f

private lemma allFin_sound {n : ℕ} {f : Fin n → Bool} (h : allFin n f = true) (i : Fin n) :
    f i = true :=
  List.all_eq_true.mp h i (List.mem_finRange i)

private lemma filter_length_eq_sum {α : Type*} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length = (l.map fun x => (p x).toNat).sum
  | [] => rfl
  | a :: t => by
    have ih := filter_length_eq_sum p t
    cases h : p a
    · simp [h, ih]
    · simp [h, ih, Nat.add_comm]

private def triFreeFin (n : ℕ) (adj : Fin n → Fin n → Bool) : Bool :=
  (List.finRange n).all fun u =>
    (List.finRange n).all fun v =>
      !adj u v || (List.finRange n).all fun w => !(adj u w && adj v w)

private def taitOkFin (n : ℕ) (adj : Fin n → Fin n → Bool) (col : Fin n → Fin n → Fin 3) : Bool :=
  (List.finRange n).all fun u =>
    (List.finRange n).all fun v =>
      !adj u v || (List.finRange n).all fun w =>
        !adj u w || (v == w) || (col u v != col u w)

private lemma degCount_eq_degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (adj : Fin n → Fin n → Bool) (hadj : ∀ u v, G.Adj u v ↔ adj u v = true) (u : Fin n) :
    degCount adj u = G.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  dsimp only [degCount]
  rw [length_filter_eq_card_filter (fun v => adj u v) (List.finRange n) (List.nodup_finRange n)]
  congr 1
  ext v
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_finRange, true_and,
    SimpleGraph.mem_neighborFinset]
  exact (hadj u v).symm

private lemma triFreeFin_of_cliqueFree {n : ℕ} (G : SimpleGraph (Fin n))
    (htri : G.CliqueFree 3)
    (adj : Fin n → Fin n → Bool) (hadj : ∀ u v, G.Adj u v ↔ adj u v = true) :
    triFreeFin n adj = true := by
  dsimp only [triFreeFin]
  rw [List.all_eq_true]
  intro u _
  rw [List.all_eq_true]
  intro v _
  by_cases huv : adj u v = true
  · simp only [huv, Bool.not_true, Bool.false_or, List.all_eq_true]
    intro w _
    by_contra hbad
    have hboth : (adj u w && adj v w) = true := by
      cases h : (adj u w && adj v w)
      · exfalso; exact hbad (by simp [h])
      · rfl
    rcases (Bool.and_eq_true _ _).mp hboth with ⟨huw, hvw⟩
    exact not_triangle htri ((hadj u v).mpr huv) ((hadj u w).mpr huw) ((hadj v w).mpr hvw)
  · have huf : adj u v = false := Bool.eq_false_iff.mpr huv
    simp [huf]

private lemma tait_of_taitOkFin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (adj : Fin n → Fin n → Bool) (hadj : ∀ u v, G.Adj u v ↔ adj u v = true)
    (col : Fin n → Fin n → Fin 3)
    (hsym : ∀ u v, col u v = col v u)
    (hok : taitOkFin n adj col = true) :
    ∃ c : Sym2 (Fin n) → Fin 3, ∀ v, Set.InjOn c ↑(G.incidenceFinset v) := by
  refine tait_of_sym_col G col hsym fun u v w huv huw hvw => ?_
  dsimp only [taitOkFin] at hok
  have h1 := List.all_eq_true.mp hok u (List.mem_finRange u)
  have h2 := List.all_eq_true.mp h1 v (List.mem_finRange v)
  have huv_b : adj u v = true := (hadj u v).mp huv
  have huw_b : adj u w = true := (hadj u w).mp huw
  simp only [huv_b, Bool.not_true, Bool.false_or] at h2
  have h3 := List.all_eq_true.mp h2 w (List.mem_finRange w)
  have hvw_b : (v == w) = false := by simp [hvw]
  simp only [huw_b, Bool.not_true, hvw_b, Bool.false_or] at h3
  intro hcol
  simp [hcol] at h3

/- Case n = 6 -/

private def col6 (u v : Fin 6) : Fin 3 :=
  let a := min u.val v.val
  let b := max u.val v.val
  match a, b with
  | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2
  | 1, 4 => 1 | 2, 4 => 2 | 3, 4 => 0
  | 1, 5 => 2 | 2, 5 => 0 | 3, 5 => 1
  | _, _ => 0

private lemma col6_sym (u v : Fin 6) : col6 u v = col6 v u := by
  dsimp only [col6]
  rw [Nat.min_comm, Nat.max_comm]

private lemma col6_prop (u v w : Fin 6)
    (huv : (u.val ∈ ([0, 4, 5] : List ℕ) ∧ v.val ∈ ([1, 2, 3] : List ℕ)) ∨
           (u.val ∈ ([1, 2, 3] : List ℕ) ∧ v.val ∈ ([0, 4, 5] : List ℕ)))
    (huw : (u.val ∈ ([0, 4, 5] : List ℕ) ∧ w.val ∈ ([1, 2, 3] : List ℕ)) ∨
           (u.val ∈ ([1, 2, 3] : List ℕ) ∧ w.val ∈ ([0, 4, 5] : List ℕ)))
    (hvw : v ≠ w) : col6 u v ≠ col6 u w := by
  revert u v w huv huw hvw
  decide

private lemma case_n6 (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (htri : G.CliqueFree 3) :
    ∃ c : Sym2 (Fin 6) → Fin 3, ∀ v, Set.InjOn c ↑(G.incidenceFinset v) := by
  obtain ⟨a, b, c, hab, hac, hbc, hN0⟩ :=
    card_eq_three_ex ((G.card_neighborFinset_eq_degree 0).trans (hdeg 0))
  have ha0 : a ≠ 0 := ((G.mem_neighborFinset 0 a).mp (by rw [hN0]; simp)).ne.symm
  have hb0 : b ≠ 0 := ((G.mem_neighborFinset 0 b).mp (by rw [hN0]; simp)).ne.symm
  have hc0 : c ≠ 0 := ((G.mem_neighborFinset 0 c).mp (by rw [hN0]; simp)).ne.symm
  let f4 : Fin 4 → Fin 6 := fun i => match i.val with | 0 => 0 | 1 => a | 2 => b | _ => c
  have hf4 : Function.Injective f4 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [f4] at hij
    all_goals first
      | rfl
      | exact absurd hij ha0.symm | exact absurd hij hb0.symm | exact absurd hij hc0.symm
      | exact absurd hij ha0 | exact absurd hij hb0 | exact absurd hij hc0
      | exact absurd hij hab | exact absurd hij hab.symm
      | exact absurd hij hac | exact absurd hij hac.symm
      | exact absurd hij hbc | exact absurd hij hbc.symm
  obtain ⟨e, he⟩ := exists_perm_of_inj (by decide : 4 ≤ 6) f4 hf4
  let G' := G.comap e
  have hdeg' : ∀ v, G'.degree v = 3 := fun v => (comap_degree G e v).trans (hdeg (e v))
  have htri' : G'.CliqueFree 3 := comap_cliqueFree G e htri
  have he0 : e 0 = 0 := he 0
  have he1 : e 1 = a := he 1
  have he2 : e 2 = b := he 2
  have he3 : e 3 = c := he 3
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
  have hno12 : ¬ G'.Adj 1 2 := fun h => not_triangle htri' ((hG0 1).mpr (Or.inl rfl)) ((hG0 2).mpr (Or.inr (Or.inl rfl))) h
  have hno13 : ¬ G'.Adj 1 3 := fun h => not_triangle htri' ((hG0 1).mpr (Or.inl rfl)) ((hG0 3).mpr (Or.inr (Or.inr rfl))) h
  have hno23 : ¬ G'.Adj 2 3 := fun h => not_triangle htri' ((hG0 2).mpr (Or.inr (Or.inl rfl))) ((hG0 3).mpr (Or.inr (Or.inr rfl))) h
  have hmid : ∀ i : Fin 6, i = 1 ∨ i = 2 ∨ i = 3 → G'.Adj i 4 ∧ G'.Adj i 5 := by
    intro i hi
    have h0i : G'.Adj i 0 := ((hG0 i).mpr hi).symm
    have hcard : ((G'.neighborFinset i).erase 0).card = 2 := by
      rw [Finset.card_erase_of_mem ((G'.mem_neighborFinset i 0).mpr h0i),
        G'.card_neighborFinset_eq_degree, hdeg' i]
    have hsub : (G'.neighborFinset i).erase 0 ⊆ {4, 5} := by
      intro w hw
      obtain ⟨hw0, hwadj⟩ := Finset.mem_erase.mp hw
      have hiw : G'.Adj i w := (G'.mem_neighborFinset i w).mp hwadj
      fin_cases w
      · exact absurd rfl hw0
      · rcases hi with rfl | rfl | rfl
        · exact absurd hiw (G'.loopless.irrefl 1)
        · exact absurd hiw.symm hno12
        · exact absurd hiw.symm hno13
      · rcases hi with rfl | rfl | rfl
        · exact absurd hiw hno12
        · exact absurd hiw (G'.loopless.irrefl 2)
        · exact absurd hiw.symm hno23
      · rcases hi with rfl | rfl | rfl
        · exact absurd hiw hno13
        · exact absurd hiw hno23
        · exact absurd hiw (G'.loopless.irrefl 3)
      · simp
      · simp
    have heq : (G'.neighborFinset i).erase 0 = {4, 5} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)
    constructor
    · have h4 : (4 : Fin 6) ∈ (G'.neighborFinset i).erase 0 := by rw [heq]; simp
      exact (G'.mem_neighborFinset i 4).mp (Finset.mem_erase.mp h4).2
    · have h5 : (5 : Fin 6) ∈ (G'.neighborFinset i).erase 0 := by rw [heq]; simp
      exact (G'.mem_neighborFinset i 5).mp (Finset.mem_erase.mp h5).2
  have hno45 : ¬ G'.Adj 4 5 := fun h => not_triangle htri' (hmid 1 (Or.inl rfl)).1 (hmid 1 (Or.inl rfl)).2 h
  have hbip : ∀ u v : Fin 6, G'.Adj u v →
      (u.val ∈ ([0, 4, 5] : List ℕ) ∧ v.val ∈ ([1, 2, 3] : List ℕ)) ∨
      (u.val ∈ ([1, 2, 3] : List ℕ) ∧ v.val ∈ ([0, 4, 5] : List ℕ)) := by
    intro u v huv
    fin_cases u <;> fin_cases v
    all_goals first
      | (left; decide)
      | (right; decide)
      | exact absurd huv (G'.loopless.irrefl _)
      | exact absurd huv hno12
      | exact absurd huv.symm hno12
      | exact absurd huv hno13
      | exact absurd huv.symm hno13
      | exact absurd huv hno23
      | exact absurd huv.symm hno23
      | exact absurd huv hno45
      | exact absurd huv.symm hno45
      | exact absurd ((hG0 _).mp huv) (by decide)
      | exact absurd ((hG0 _).mp huv.symm) (by decide)
  exact tait_of_comap G e (tait_of_sym_col G' col6 col6_sym
    (fun u v w huv huw hvw => col6_prop u v w (hbip u v huv) (hbip u w huw) hvw))

/- Case n = 8 -/

private def pair4 (b : Fin 6) : Fin 8 × Fin 8 :=
  match b.val with
  | 0 => (4, 5)
  | 1 => (4, 6)
  | 2 => (4, 7)
  | 3 => (5, 6)
  | 4 => (5, 7)
  | _ => (6, 7)

private lemma pair4_ge4 : ∀ b : Fin 6, 4 ≤ (pair4 b).1.val ∧ 4 ≤ (pair4 b).2.val := by
  decide

private lemma exists_pair4_fin : ∀ u v : Fin 8, 4 ≤ u.val → 4 ≤ v.val → u ≠ v →
    ∃ b : Fin 6, ∀ x : Fin 8, (x = u ∨ x = v) ↔ (x = (pair4 b).1 ∨ x = (pair4 b).2) := by
  decide

private def mkAdj8 (b2 b3 : Fin 6) (b46 b47 b56 b57 b67 : Bool) (u v : Fin 8) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  let p2 := pair4 b2
  let p3 := pair4 b3
  if a == 0 then b == 1 || b == 2 || b == 3
  else if a == 1 then b == 4 || b == 5
  else if a == 2 then b == p2.1.val || b == p2.2.val
  else if a == 3 then b == p3.1.val || b == p3.2.val
  else if a == 4 && b == 6 then b46
  else if a == 4 && b == 7 then b47
  else if a == 5 && b == 6 then b56
  else if a == 5 && b == 7 then b57
  else if a == 6 && b == 7 then b67
  else false

private def color8 (b2 b3 : Fin 6) (m : ℕ) (u v : Fin 8) : Fin 3 :=
  let a := min u.val v.val
  let b := max u.val v.val
  match b2.val, b3.val, m with
  | 1, 3, 26 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 6 => 2 | 3, 6 => 1 | 4, 7 => 2 | 5, 7 => 1 | _, _ => 0
  | 1, 4, 22 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 6 => 2 | 3, 7 => 1 | 4, 7 => 2 | 5, 6 => 1 | _, _ => 0
  | 1, 5, 14 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 6 => 2 | 3, 7 => 1 | 4, 7 => 2 | 5, 6 => 1 | _, _ => 0
  | 2, 3, 25 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 7 => 2 | 3, 6 => 1 | 4, 6 => 2 | 5, 7 => 1 | _, _ => 0
  | 2, 4, 21 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 7 => 2 | 3, 7 => 1 | 4, 6 => 2 | 5, 6 => 1 | _, _ => 0
  | 2, 5, 13 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 7 => 2 | 3, 7 => 1 | 4, 6 => 2 | 5, 6 => 1 | _, _ => 0
  | 3, 1, 26 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 6 => 2 | 3, 6 => 1 | 4, 7 => 2 | 5, 7 => 1 | _, _ => 0
  | 3, 2, 25 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 2 | 1, 5 => 1 | 2, 6 => 2 | 3, 7 => 1 | 4, 6 => 1 | 5, 7 => 2 | _, _ => 0
  | 3, 5, 11 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 6 => 2 | 3, 6 => 1 | 4, 7 => 2 | 5, 7 => 1 | _, _ => 0
  | 4, 1, 22 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 2 | 1, 5 => 1 | 2, 7 => 2 | 3, 6 => 1 | 4, 7 => 1 | 5, 6 => 2 | _, _ => 0
  | 4, 2, 21 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 7 => 2 | 3, 7 => 1 | 4, 6 => 2 | 5, 6 => 1 | _, _ => 0
  | 4, 5, 7 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 7 => 2 | 3, 7 => 1 | 4, 6 => 2 | 5, 6 => 1 | _, _ => 0
  | 5, 1, 14 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 6 => 2 | 3, 6 => 1 | 4, 7 => 2 | 5, 7 => 1 | _, _ => 0
  | 5, 2, 13 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 7 => 2 | 3, 7 => 1 | 4, 6 => 2 | 5, 6 => 1 | _, _ => 0
  | 5, 3, 11 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 7 => 2 | 3, 6 => 1 | 4, 6 => 2 | 5, 7 => 1 | _, _ => 0
  | 5, 4, 7 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 7 => 2 | 3, 7 => 1 | 4, 6 => 2 | 5, 6 => 1 | _, _ => 0
  | _, _, _ => 0

private lemma color8_sym (b2 b3 : Fin 6) (m : ℕ) (u v : Fin 8) :
    color8 b2 b3 m u v = color8 b2 b3 m v u := by
  dsimp only [color8]
  rw [Nat.min_comm, Nat.max_comm]

private def base8 (p2 p3 : Fin 8 × Fin 8) (v : ℕ) : ℕ :=
  (v == 4 || v == 5).toNat +
  (v == p2.1.val || v == p2.2.val).toNat +
  (v == p3.1.val || v == p3.2.val).toNat

private def check8Fast : Bool :=
  allFin 6 fun b2 => allFin 6 fun b3 =>
    let p2 := pair4 b2
    let p3 := pair4 b3
    let d4 := base8 p2 p3 4
    let d5 := base8 p2 p3 5
    let d6 := base8 p2 p3 6
    let d7 := base8 p2 p3 7
    allBool fun b46 => allBool fun b47 =>
      if d4 + b46.toNat + b47.toNat != 3 then true
      else allBool fun b56 => allBool fun b57 =>
        if d5 + b56.toNat + b57.toNat != 3 then true
        else allBool fun b67 =>
          if d6 + b46.toNat + b56.toNat + b67.toNat != 3 then true
          else if d7 + b47.toNat + b57.toNat + b67.toNat != 3 then true
          else
            let adj := mkAdj8 b2 b3 b46 b47 b56 b57 b67
            if !triFreeFin 8 adj then true
            else taitOkFin 8 adj (color8 b2 b3
              (b46.toNat + 2 * b47.toNat + 4 * b56.toNat + 8 * b57.toNat + 16 * b67.toNat))

private lemma check8Fast_eq : check8Fast = true := by decide +kernel

private lemma degCount8_eq (b2 b3 : Fin 6) (b46 b47 b56 b57 b67 : Bool) :
    let adj := mkAdj8 b2 b3 b46 b47 b56 b57 b67
    let p2 := pair4 b2
    let p3 := pair4 b3
    degCount adj 4 = base8 p2 p3 4 + b46.toNat + b47.toNat ∧
    degCount adj 5 = base8 p2 p3 5 + b56.toNat + b57.toNat ∧
    degCount adj 6 = base8 p2 p3 6 + b46.toNat + b56.toNat + b67.toNat ∧
    degCount adj 7 = base8 p2 p3 7 + b47.toNat + b57.toNat + b67.toNat := by
  intro adj p2 p3
  have hfin : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [degCount, filter_length_eq_sum, hfin]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    change 0 + (1 + ((4 == p2.1.val || 4 == p2.2.val).toNat + ((4 == p3.1.val || 4 == p3.2.val).toNat +
      (0 + (0 + (b46.toNat + (b47.toNat + 0))))))) =
      1 + (4 == p2.1.val || 4 == p2.2.val).toNat + (4 == p3.1.val || 4 == p3.2.val).toNat +
      b46.toNat + b47.toNat
    omega
  · rw [degCount, filter_length_eq_sum, hfin]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    change 0 + (1 + ((5 == p2.1.val || 5 == p2.2.val).toNat + ((5 == p3.1.val || 5 == p3.2.val).toNat +
      (0 + (0 + (b56.toNat + (b57.toNat + 0))))))) =
      1 + (5 == p2.1.val || 5 == p2.2.val).toNat + (5 == p3.1.val || 5 == p3.2.val).toNat +
      b56.toNat + b57.toNat
    omega
  · rw [degCount, filter_length_eq_sum, hfin]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    change 0 + (0 + ((6 == p2.1.val || 6 == p2.2.val).toNat + ((6 == p3.1.val || 6 == p3.2.val).toNat +
      (b46.toNat + (b56.toNat + (0 + (b67.toNat + 0))))))) =
      0 + (6 == p2.1.val || 6 == p2.2.val).toNat + (6 == p3.1.val || 6 == p3.2.val).toNat +
      b46.toNat + b56.toNat + b67.toNat
    omega
  · rw [degCount, filter_length_eq_sum, hfin]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    change 0 + (0 + ((7 == p2.1.val || 7 == p2.2.val).toNat + ((7 == p3.1.val || 7 == p3.2.val).toNat +
      (b47.toNat + (b57.toNat + (b67.toNat + (0 + 0))))))) =
      0 + (7 == p2.1.val || 7 == p2.2.val).toNat + (7 == p3.1.val || 7 == p3.2.val).toNat +
      b47.toNat + b57.toNat + b67.toNat
    omega

private lemma check8Fast_sound (b2 b3 : Fin 6) (b46 b47 b56 b57 b67 : Bool)
    (h4 : base8 (pair4 b2) (pair4 b3) 4 + b46.toNat + b47.toNat = 3)
    (h5 : base8 (pair4 b2) (pair4 b3) 5 + b56.toNat + b57.toNat = 3)
    (h6 : base8 (pair4 b2) (pair4 b3) 6 + b46.toNat + b56.toNat + b67.toNat = 3)
    (h7 : base8 (pair4 b2) (pair4 b3) 7 + b47.toNat + b57.toNat + b67.toNat = 3)
    (htri : triFreeFin 8 (mkAdj8 b2 b3 b46 b47 b56 b57 b67) = true) :
    taitOkFin 8 (mkAdj8 b2 b3 b46 b47 b56 b57 b67)
      (color8 b2 b3 (b46.toNat + 2 * b47.toNat + 4 * b56.toNat + 8 * b57.toNat + 16 * b67.toNat)) = true := by
  have h0 := allFin_sound (allFin_sound check8Fast_eq b2) b3
  dsimp only at h0
  have h1 := allBool_sound (allBool_sound h0 b46) b47
  rw [if_neg (by simp [h4])] at h1
  have h2 := allBool_sound (allBool_sound h1 b56) b57
  rw [if_neg (by simp [h5])] at h2
  have h3 := allBool_sound h2 b67
  rw [if_neg (by simp [h6]), if_neg (by simp [h7]), if_neg (by simp [htri])] at h3
  exact h3

private lemma mkAdj8_sym (b2 b3 : Fin 6) (b46 b47 b56 b57 b67 : Bool) (u v : Fin 8) :
    mkAdj8 b2 b3 b46 b47 b56 b57 b67 u v = mkAdj8 b2 b3 b46 b47 b56 b57 b67 v u := by
  dsimp only [mkAdj8]
  rw [Nat.min_comm, Nat.max_comm]

private lemma mkAdj8_diag (b2 b3 : Fin 6) (b46 b47 b56 b57 b67 : Bool) (u : Fin 8) :
    mkAdj8 b2 b3 b46 b47 b56 b57 b67 u u = false := by
  have h2 := pair4_ge4 b2
  have h3 := pair4_ge4 b3
  dsimp only [mkAdj8]
  fin_cases u <;> simp <;> exact ⟨by omega, by omega⟩

private lemma case_n8 (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (htri : G.CliqueFree 3) :
    ∃ c : Sym2 (Fin 8) → Fin 3, ∀ v, Set.InjOn c ↑(G.incidenceFinset v) := by
  obtain ⟨a, b, c, hab, hac, hbc, hN0⟩ :=
    card_eq_three_ex ((G.card_neighborFinset_eq_degree 0).trans (hdeg 0))
  have ha0 : G.Adj 0 a := (G.mem_neighborFinset 0 a).mp (by rw [hN0]; simp)
  have hb0 : G.Adj 0 b := (G.mem_neighborFinset 0 b).mp (by rw [hN0]; simp)
  have hc0 : G.Adj 0 c := (G.mem_neighborFinset 0 c).mp (by rw [hN0]; simp)
  have hcard1 : ((G.neighborFinset a).erase 0).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset a 0).mpr ha0.symm),
      G.card_neighborFinset_eq_degree, hdeg a]
  obtain ⟨d, f, hdf, hNa⟩ := card_eq_two_ex hcard1
  have hd_mem : d ∈ (G.neighborFinset a).erase 0 := by rw [hNa]; simp
  have hf_mem : f ∈ (G.neighborFinset a).erase 0 := by rw [hNa]; simp
  have hd0 : d ≠ 0 := (Finset.mem_erase.mp hd_mem).1
  have hf0 : f ≠ 0 := (Finset.mem_erase.mp hf_mem).1
  have had : G.Adj a d := (G.mem_neighborFinset a d).mp (Finset.mem_erase.mp hd_mem).2
  have haf : G.Adj a f := (G.mem_neighborFinset a f).mp (Finset.mem_erase.mp hf_mem).2
  have hda : d ≠ a := had.ne.symm
  have hfa : f ≠ a := haf.ne.symm
  have hdb : d ≠ b := fun h => by subst h; exact not_triangle htri ha0 hb0 had
  have hdc : d ≠ c := fun h => by subst h; exact not_triangle htri ha0 hc0 had
  have hfb : f ≠ b := fun h => by subst h; exact not_triangle htri ha0 hb0 haf
  have hfc : f ≠ c := fun h => by subst h; exact not_triangle htri ha0 hc0 haf
  let l6 : List (Fin 8) := [0, a, b, c, d, f]
  have hpw6 : AllDiff l6 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ⟨(fun _ h => by cases h), trivial⟩⟩
    · intro w hw; simp at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact ha0.ne
      · exact hb0.ne
      · exact hc0.ne
      · exact hd0.symm
      · exact hf0.symm
    · intro w hw; simp at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact hab
      · exact hac
      · exact hda.symm
      · exact hfa.symm
    · intro w hw; simp at hw
      rcases hw with rfl | rfl | rfl
      · exact hbc
      · exact hdb.symm
      · exact hfb.symm
    · intro w hw; simp at hw
      rcases hw with rfl | rfl
      · exact hdc.symm
      · exact hfc.symm
    · intro w hw; simp at hw
      rcases hw with rfl
      exact hdf
  let f6 : Fin 6 → Fin 8 := fun i => listGet 0 l6 i.val
  have hf6 : Function.Injective f6 := fin_list_inj 0 l6 rfl hpw6
  obtain ⟨e, he⟩ := exists_perm_of_inj (by decide : 6 ≤ 8) f6 hf6
  let G' := G.comap e
  have hdeg' : ∀ v, G'.degree v = 3 := fun v => (comap_degree G e v).trans (hdeg (e v))
  have htri' : G'.CliqueFree 3 := comap_cliqueFree G e htri
  have he0 : e 0 = 0 := he 0
  have he1 : e 1 = a := he 1
  have he2 : e 2 = b := he 2
  have he3 : e 3 = c := he 3
  have he4 : e 4 = d := he 4
  have he5 : e 5 = f := he 5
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
  have hG1 : ∀ v : Fin 8, G'.Adj 1 v ↔ v = 0 ∨ v = 4 ∨ v = 5 := by
    intro v
    change G.Adj (e 1) (e v) ↔ _
    rw [he1]
    by_cases hv0 : v = 0
    · subst hv0; simp [he0, ha0.symm]
    · have hev0 : e v ≠ 0 := fun h => hv0 (e.injective (h.trans he0.symm))
      have hiff : G.Adj a (e v) ↔ e v ∈ (G.neighborFinset a).erase 0 := by
        simp [Finset.mem_erase, SimpleGraph.mem_neighborFinset, hev0]
      rw [hiff, hNa]
      simp only [Finset.mem_insert, Finset.mem_singleton, hv0, false_or]
      rw [← he4, ← he5]
      constructor
      · rintro (h | h)
        · exact Or.inl (e.injective h)
        · exact Or.inr (e.injective h)
      · rintro (rfl | rfl) <;> simp
  have hno23 : ¬ G'.Adj 2 3 := fun h => not_triangle htri' ((hG0 2).mpr (Or.inr (Or.inl rfl))) ((hG0 3).mpr (Or.inr (Or.inr rfl))) h
  have hno45 : ¬ G'.Adj 4 5 := fun h => not_triangle htri' ((hG1 4).mpr (Or.inr (Or.inl rfl))) ((hG1 5).mpr (Or.inr (Or.inr rfl))) h
  have extract_pair : ∀ t : Fin 8, t = 2 ∨ t = 3 →
      ∃ bt : Fin 6, ∀ v : Fin 8, G'.Adj t v ↔ v = 0 ∨ v = (pair4 bt).1 ∨ v = (pair4 bt).2 := by
    intro t ht
    have ht0 : G'.Adj t 0 := ((hG0 t).mpr (by rcases ht with rfl | rfl <;> simp)).symm
    have hcardt : ((G'.neighborFinset t).erase 0).card = 2 := by
      rw [Finset.card_erase_of_mem ((G'.mem_neighborFinset t 0).mpr ht0),
        G'.card_neighborFinset_eq_degree, hdeg' t]
    obtain ⟨u, v, huv, hst⟩ := card_eq_two_ex hcardt
    have hge4 : ∀ x ∈ (G'.neighborFinset t).erase 0, 4 ≤ x.val := by
      intro x hx
      obtain ⟨hx0, hxadj⟩ := Finset.mem_erase.mp hx
      have htx : G'.Adj t x := (G'.mem_neighborFinset t x).mp hxadj
      fin_cases x
      · exact absurd rfl hx0
      · have h1t := (hG1 t).mp htx.symm
        rcases ht with rfl | rfl <;> simp at h1t
      · rcases ht with rfl | rfl
        · exact absurd htx (G'.loopless.irrefl 2)
        · exact absurd htx.symm hno23
      · rcases ht with rfl | rfl
        · exact absurd htx hno23
        · exact absurd htx (G'.loopless.irrefl 3)
      · decide
      · decide
      · decide
      · decide
    have hu4 : 4 ≤ u.val := hge4 u (by rw [hst]; simp)
    have hv4 : 4 ≤ v.val := hge4 v (by rw [hst]; simp)
    obtain ⟨bt, hbt⟩ := exists_pair4_fin u v hu4 hv4 huv
    refine ⟨bt, fun w => ?_⟩
    by_cases hw0 : w = 0
    · subst hw0; simp [ht0]
    · have hiff : G'.Adj t w ↔ w ∈ (G'.neighborFinset t).erase 0 := by
        simp [Finset.mem_erase, SimpleGraph.mem_neighborFinset, hw0]
      rw [hiff, hst]
      simp only [Finset.mem_insert, Finset.mem_singleton, hw0, false_or]
      exact hbt w
  obtain ⟨b2, hb2⟩ := extract_pair 2 (Or.inl rfl)
  obtain ⟨b3, hb3⟩ := extract_pair 3 (Or.inr rfl)
  let b46 := decide (G'.Adj 4 6)
  let b47 := decide (G'.Adj 4 7)
  let b56 := decide (G'.Adj 5 6)
  let b57 := decide (G'.Adj 5 7)
  let b67 := decide (G'.Adj 6 7)
  let adj := mkAdj8 b2 b3 b46 b47 b56 b57 b67
  have hadj_lt : ∀ u v : Fin 8, u.val < v.val → (G'.Adj u v ↔ adj u v = true) := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> dsimp only at huv
    all_goals first
      | omega
      | simp [adj, mkAdj8, hG0, hG1, hb2, hb3, hno45, b46, b47, b56, b57, b67, Fin.ext_iff]
  have hadj : ∀ u v : Fin 8, G'.Adj u v ↔ adj u v = true := by
    intro u v
    rcases lt_trichotomy u.val v.val with hlt | heq | hgt
    · exact hadj_lt u v hlt
    · have huv : u = v := Fin.ext heq
      subst huv
      simp [adj, mkAdj8_diag]
    · dsimp only [adj]
      rw [adj_comm_iff G', mkAdj8_sym]
      exact hadj_lt v u hgt
  have hdeqs := degCount8_eq b2 b3 b46 b47 b56 b57 b67
  have h4 : base8 (pair4 b2) (pair4 b3) 4 + b46.toNat + b47.toNat = 3 :=
    hdeqs.1.symm.trans ((degCount_eq_degree G' adj hadj 4).trans (hdeg' 4))
  have h5 : base8 (pair4 b2) (pair4 b3) 5 + b56.toNat + b57.toNat = 3 :=
    hdeqs.2.1.symm.trans ((degCount_eq_degree G' adj hadj 5).trans (hdeg' 5))
  have h6 : base8 (pair4 b2) (pair4 b3) 6 + b46.toNat + b56.toNat + b67.toNat = 3 :=
    hdeqs.2.2.1.symm.trans ((degCount_eq_degree G' adj hadj 6).trans (hdeg' 6))
  have h7 : base8 (pair4 b2) (pair4 b3) 7 + b47.toNat + b57.toNat + b67.toNat = 3 :=
    hdeqs.2.2.2.symm.trans ((degCount_eq_degree G' adj hadj 7).trans (hdeg' 7))
  have htri_b : triFreeFin 8 adj = true := triFreeFin_of_cliqueFree G' htri' adj hadj
  have hchk := check8Fast_sound b2 b3 b46 b47 b56 b57 b67 h4 h5 h6 h7 htri_b
  exact tait_of_comap G e (tait_of_taitOkFin G' adj hadj _ (color8_sym _ _ _) hchk)

/- Case n = 10, Branch A (No 4-cycle -> Petersen) -/

private def petersenEdges : List (Fin 10 × Fin 10) :=
  [(0, 1), (0, 4), (0, 5), (1, 2), (1, 6), (2, 3), (2, 7), (3, 4),
   (3, 8), (4, 9), (5, 7), (5, 8), (6, 8), (6, 9), (7, 9)]

private def petersenFinset : Finset (Sym2 (Fin 10)) :=
  (petersenEdges.map fun p => s(p.1, p.2)).toFinset

private def petersenAdj (u v : Fin 10) : Bool :=
  petersenEdges.any fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

private lemma petersen_mem_finset : ∀ u v : Fin 10,
    petersenAdj u v = true → s(u, v) ∈ petersenFinset := by
  decide

private lemma petersen_of_mem_finset : ∀ u v : Fin 10,
    s(u, v) ∈ petersenFinset → petersenAdj u v = true := by
  decide

private lemma case_n10_noC4 (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (htri : G.CliqueFree 3)
    (hnoC4 : ∀ a b c d : Fin 10, a ≠ c → b ≠ d →
      G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → False) :
    ∃ f : Fin 10 ↪ Fin 10, G.edgeFinset = petersenFinset.map f.sym2Map := by
  obtain ⟨v1, v2, v3, h12, h13, h23, hN0⟩ :=
    card_eq_three_ex ((G.card_neighborFinset_eq_degree 0).trans (hdeg 0))
  have hv01 : G.Adj 0 v1 := (G.mem_neighborFinset 0 v1).mp (by rw [hN0]; simp)
  have hv02 : G.Adj 0 v2 := (G.mem_neighborFinset 0 v2).mp (by rw [hN0]; simp)
  have hv03 : G.Adj 0 v3 := (G.mem_neighborFinset 0 v3).mp (by rw [hN0]; simp)
  have hcard1 : ((G.neighborFinset v1).erase 0).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v1 0).mpr hv01.symm),
      G.card_neighborFinset_eq_degree, hdeg v1]
  have hcard2 : ((G.neighborFinset v2).erase 0).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v2 0).mpr hv02.symm),
      G.card_neighborFinset_eq_degree, hdeg v2]
  have hcard3 : ((G.neighborFinset v3).erase 0).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v3 0).mpr hv03.symm),
      G.card_neighborFinset_eq_degree, hdeg v3]
  obtain ⟨x0, x1, hx01, hNx⟩ := card_eq_two_ex hcard1
  obtain ⟨y0, y1, hy01, hNy⟩ := card_eq_two_ex hcard2
  obtain ⟨z0, z1, hz01, hNz⟩ := card_eq_two_ex hcard3
  have hx0m : x0 ∈ (G.neighborFinset v1).erase 0 := by rw [hNx]; simp
  have hx1m : x1 ∈ (G.neighborFinset v1).erase 0 := by rw [hNx]; simp
  have hy0m : y0 ∈ (G.neighborFinset v2).erase 0 := by rw [hNy]; simp
  have hy1m : y1 ∈ (G.neighborFinset v2).erase 0 := by rw [hNy]; simp
  have hz0m : z0 ∈ (G.neighborFinset v3).erase 0 := by rw [hNz]; simp
  have hz1m : z1 ∈ (G.neighborFinset v3).erase 0 := by rw [hNz]; simp
  have hx0_0 : x0 ≠ 0 := (Finset.mem_erase.mp hx0m).1
  have hx1_0 : x1 ≠ 0 := (Finset.mem_erase.mp hx1m).1
  have hy0_0 : y0 ≠ 0 := (Finset.mem_erase.mp hy0m).1
  have hy1_0 : y1 ≠ 0 := (Finset.mem_erase.mp hy1m).1
  have hz0_0 : z0 ≠ 0 := (Finset.mem_erase.mp hz0m).1
  have hz1_0 : z1 ≠ 0 := (Finset.mem_erase.mp hz1m).1
  have h1x0 : G.Adj v1 x0 := (G.mem_neighborFinset v1 x0).mp (Finset.mem_erase.mp hx0m).2
  have h1x1 : G.Adj v1 x1 := (G.mem_neighborFinset v1 x1).mp (Finset.mem_erase.mp hx1m).2
  have h2y0 : G.Adj v2 y0 := (G.mem_neighborFinset v2 y0).mp (Finset.mem_erase.mp hy0m).2
  have h2y1 : G.Adj v2 y1 := (G.mem_neighborFinset v2 y1).mp (Finset.mem_erase.mp hy1m).2
  have h3z0 : G.Adj v3 z0 := (G.mem_neighborFinset v3 z0).mp (Finset.mem_erase.mp hz0m).2
  have h3z1 : G.Adj v3 z1 := (G.mem_neighborFinset v3 z1).mp (Finset.mem_erase.mp hz1m).2
  have hdisj : ∀ {u w p : Fin 10}, G.Adj 0 u → G.Adj 0 w → u ≠ w → G.Adj u p → p ≠ 0 →
      ¬ G.Adj w p := by
    intro u w p h0u h0w huw hup hp0 hwp
    exact hnoC4 0 u p w hp0.symm huw h0u hup hwp.symm h0w.symm
  have hne_top : ∀ {u w p : Fin 10}, G.Adj 0 u → G.Adj 0 w → G.Adj u p → p ≠ w := by
    intro u w p h0u h0w hup hpw
    subst hpw
    exact not_triangle htri h0u h0w hup
  let l10 : List (Fin 10) := [0, v1, v2, v3, x0, x1, y0, y1, z0, z1]
  have hpw10 : AllDiff l10 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨(fun _ h => by cases h), trivial⟩⟩
    · intro w hw; simp at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hv01.ne
      · exact hv02.ne
      · exact hv03.ne
      · exact hx0_0.symm
      · exact hx1_0.symm
      · exact hy0_0.symm
      · exact hy1_0.symm
      · exact hz0_0.symm
      · exact hz1_0.symm
    · intro w hw; simp at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h12
      · exact h13
      · exact h1x0.ne
      · exact h1x1.ne
      · exact (hne_top hv02 hv01 h2y0).symm
      · exact (hne_top hv02 hv01 h2y1).symm
      · exact (hne_top hv03 hv01 h3z0).symm
      · exact (hne_top hv03 hv01 h3z1).symm
    · intro w hw; simp at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h23
      · exact (hne_top hv01 hv02 h1x0).symm
      · exact (hne_top hv01 hv02 h1x1).symm
      · exact h2y0.ne
      · exact h2y1.ne
      · exact (hne_top hv03 hv02 h3z0).symm
      · exact (hne_top hv03 hv02 h3z1).symm
    · intro w hw; simp at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hne_top hv01 hv03 h1x0).symm
      · exact (hne_top hv01 hv03 h1x1).symm
      · exact (hne_top hv02 hv03 h2y0).symm
      · exact (hne_top hv02 hv03 h2y1).symm
      · exact h3z0.ne
      · exact h3z1.ne
    · intro w hw; simp at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact hx01
      · exact fun h => hdisj hv01 hv02 h12 h1x0 hx0_0 (h.symm ▸ h2y0)
      · exact fun h => hdisj hv01 hv02 h12 h1x0 hx0_0 (h.symm ▸ h2y1)
      · exact fun h => hdisj hv01 hv03 h13 h1x0 hx0_0 (h.symm ▸ h3z0)
      · exact fun h => hdisj hv01 hv03 h13 h1x0 hx0_0 (h.symm ▸ h3z1)
    · intro w hw; simp at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact fun h => hdisj hv01 hv02 h12 h1x1 hx1_0 (h.symm ▸ h2y0)
      · exact fun h => hdisj hv01 hv02 h12 h1x1 hx1_0 (h.symm ▸ h2y1)
      · exact fun h => hdisj hv01 hv03 h13 h1x1 hx1_0 (h.symm ▸ h3z0)
      · exact fun h => hdisj hv01 hv03 h13 h1x1 hx1_0 (h.symm ▸ h3z1)
    · intro w hw; simp at hw
      rcases hw with rfl | rfl | rfl
      · exact hy01
      · exact fun h => hdisj hv02 hv03 h23 h2y0 hy0_0 (h.symm ▸ h3z0)
      · exact fun h => hdisj hv02 hv03 h23 h2y0 hy0_0 (h.symm ▸ h3z1)
    · intro w hw; simp at hw
      rcases hw with rfl | rfl
      · exact fun h => hdisj hv02 hv03 h23 h2y1 hy1_0 (h.symm ▸ h3z0)
      · exact fun h => hdisj hv02 hv03 h23 h2y1 hy1_0 (h.symm ▸ h3z1)
    · intro w hw; simp at hw
      rcases hw with rfl
      exact hz01
  let f10 : Fin 10 → Fin 10 := fun i => listGet 0 l10 i.val
  have hf10 : Function.Injective f10 := fin_list_inj 0 l10 rfl hpw10
  let e : Fin 10 ≃ Fin 10 := Equiv.ofBijective f10 (Finite.injective_iff_bijective.mp hf10)
  let G' := G.comap e
  have hdeg' : ∀ v, G'.degree v = 3 := fun v => (comap_degree G e v).trans (hdeg (e v))
  have htri' : G'.CliqueFree 3 := comap_cliqueFree G e htri
  have hnoC4' : ∀ a b c d : Fin 10, a ≠ c → b ≠ d →
      G'.Adj a b → G'.Adj b c → G'.Adj c d → G'.Adj d a → False := by
    intro a b c d hac hbd hab hbc hcd hda
    exact hnoC4 (e a) (e b) (e c) (e d) (fun h => hac (e.injective h))
      (fun h => hbd (e.injective h)) hab hbc hcd hda
  have he0 : e 0 = 0 := rfl
  have he1 : e 1 = v1 := rfl
  have he2 : e 2 = v2 := rfl
  have he3 : e 3 = v3 := rfl
  have he4 : e 4 = x0 := rfl
  have he5 : e 5 = x1 := rfl
  have he6 : e 6 = y0 := rfl
  have he7 : e 7 = y1 := rfl
  have he8 : e 8 = z0 := rfl
  have he9 : e 9 = z1 := rfl
  have hG0 : ∀ v : Fin 10, G'.Adj 0 v ↔ v = 1 ∨ v = 2 ∨ v = 3 := by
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
  have hG1 : ∀ v : Fin 10, G'.Adj 1 v ↔ v = 0 ∨ v = 4 ∨ v = 5 := by
    intro v
    change G.Adj v1 (e v) ↔ _
    by_cases hv0 : v = 0
    · subst hv0; simp [he0, hv01.symm]
    · have hev0 : e v ≠ 0 := fun h => hv0 (e.injective (h.trans he0.symm))
      have hiff : G.Adj v1 (e v) ↔ e v ∈ (G.neighborFinset v1).erase 0 := by
        simp [Finset.mem_erase, SimpleGraph.mem_neighborFinset, hev0]
      rw [hiff, hNx]
      simp only [Finset.mem_insert, Finset.mem_singleton, hv0, false_or]
      rw [← he4, ← he5]
      constructor
      · rintro (h | h)
        · exact Or.inl (e.injective h)
        · exact Or.inr (e.injective h)
      · rintro (rfl | rfl) <;> simp
  have hG2 : ∀ v : Fin 10, G'.Adj 2 v ↔ v = 0 ∨ v = 6 ∨ v = 7 := by
    intro v
    change G.Adj v2 (e v) ↔ _
    by_cases hv0 : v = 0
    · subst hv0; simp [he0, hv02.symm]
    · have hev0 : e v ≠ 0 := fun h => hv0 (e.injective (h.trans he0.symm))
      have hiff : G.Adj v2 (e v) ↔ e v ∈ (G.neighborFinset v2).erase 0 := by
        simp [Finset.mem_erase, SimpleGraph.mem_neighborFinset, hev0]
      rw [hiff, hNy]
      simp only [Finset.mem_insert, Finset.mem_singleton, hv0, false_or]
      rw [← he6, ← he7]
      constructor
      · rintro (h | h)
        · exact Or.inl (e.injective h)
        · exact Or.inr (e.injective h)
      · rintro (rfl | rfl) <;> simp
  have hG3 : ∀ v : Fin 10, G'.Adj 3 v ↔ v = 0 ∨ v = 8 ∨ v = 9 := by
    intro v
    change G.Adj v3 (e v) ↔ _
    by_cases hv0 : v = 0
    · subst hv0; simp [he0, hv03.symm]
    · have hev0 : e v ≠ 0 := fun h => hv0 (e.injective (h.trans he0.symm))
      have hiff : G.Adj v3 (e v) ↔ e v ∈ (G.neighborFinset v3).erase 0 := by
        simp [Finset.mem_erase, SimpleGraph.mem_neighborFinset, hev0]
      rw [hiff, hNz]
      simp only [Finset.mem_insert, Finset.mem_singleton, hv0, false_or]
      rw [← he8, ← he9]
      constructor
      · rintro (h | h)
        · exact Or.inl (e.injective h)
        · exact Or.inr (e.injective h)
      · rintro (rfl | rfl) <;> simp
  have hno45 : ¬ G'.Adj 4 5 := fun h => not_triangle htri' ((hG1 4).mpr (Or.inr (Or.inl rfl))) ((hG1 5).mpr (Or.inr (Or.inr rfl))) h
  have hno67 : ¬ G'.Adj 6 7 := fun h => not_triangle htri' ((hG2 6).mpr (Or.inr (Or.inl rfl))) ((hG2 7).mpr (Or.inr (Or.inr rfl))) h
  have hno89 : ¬ G'.Adj 8 9 := fun h => not_triangle htri' ((hG3 8).mpr (Or.inr (Or.inl rfl))) ((hG3 9).mpr (Or.inr (Or.inr rfl))) h
  -- Vertex 4 has 2 neighbors in {6,7,8,9}, one in {6,7} and one in {8,9}
  have h4_1 : G'.Adj 4 1 := ((hG1 4).mpr (Or.inr (Or.inl rfl))).symm
  have hcard4 : ((G'.neighborFinset 4).erase 1).card = 2 := by
    rw [Finset.card_erase_of_mem ((G'.mem_neighborFinset 4 1).mpr h4_1),
      G'.card_neighborFinset_eq_degree, hdeg' 4]
  obtain ⟨a4, b4, hab4, hN4⟩ := card_eq_two_ex hcard4
  have ha4_mem : a4 ∈ (G'.neighborFinset 4).erase 1 := by rw [hN4]; simp
  have hb4_mem : b4 ∈ (G'.neighborFinset 4).erase 1 := by rw [hN4]; simp
  have h4a : G'.Adj 4 a4 := (G'.mem_neighborFinset 4 a4).mp (Finset.mem_erase.mp ha4_mem).2
  have h4b : G'.Adj 4 b4 := (G'.mem_neighborFinset 4 b4).mp (Finset.mem_erase.mp hb4_mem).2
  have h4_in : ∀ w ∈ (G'.neighborFinset 4).erase 1, w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 9 := by
    intro w hw
    obtain ⟨hw1, hwadj⟩ := Finset.mem_erase.mp hw
    have h4w : G'.Adj 4 w := (G'.mem_neighborFinset 4 w).mp hwadj
    fin_cases w
    · exact absurd ((hG0 4).mp h4w.symm) (by decide)
    · exact absurd rfl hw1
    · exact absurd ((hG2 4).mp h4w.symm) (by decide)
    · exact absurd ((hG3 4).mp h4w.symm) (by decide)
    · exact absurd h4w (G'.loopless.irrefl 4)
    · exact absurd h4w hno45
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hnot_both67 : ¬ (G'.Adj 4 6 ∧ G'.Adj 4 7) := fun ⟨h6, h7⟩ =>
    hnoC4' 2 6 4 7 (by decide) (by decide)
      ((hG2 6).mpr (Or.inr (Or.inl rfl))) h6.symm h7 ((hG2 7).mpr (Or.inr (Or.inr rfl))).symm
  have hnot_both89 : ¬ (G'.Adj 4 8 ∧ G'.Adj 4 9) := fun ⟨h8, h9⟩ =>
    hnoC4' 3 8 4 9 (by decide) (by decide)
      ((hG3 8).mpr (Or.inr (Or.inl rfl))) h8.symm h9 ((hG3 9).mpr (Or.inr (Or.inr rfl))).symm
  have hex_u68 : ∃ u6 u7 u8 u9 : Fin 10,
      ((u6 = 6 ∧ u7 = 7) ∨ (u6 = 7 ∧ u7 = 6)) ∧
      ((u8 = 8 ∧ u9 = 9) ∨ (u8 = 9 ∧ u9 = 8)) ∧
      G'.Adj 4 u6 ∧ G'.Adj 4 u8 := by
    rcases h4_in a4 ha4_mem with rfl | rfl | rfl | rfl
    · rcases h4_in b4 hb4_mem with rfl | rfl | rfl | rfl
      · exact absurd rfl hab4
      · exact absurd ⟨h4a, h4b⟩ hnot_both67
      · exact ⟨6, 7, 8, 9, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, h4a, h4b⟩
      · exact ⟨6, 7, 9, 8, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, h4a, h4b⟩
    · rcases h4_in b4 hb4_mem with rfl | rfl | rfl | rfl
      · exact absurd ⟨h4b, h4a⟩ hnot_both67
      · exact absurd rfl hab4
      · exact ⟨7, 6, 8, 9, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, h4a, h4b⟩
      · exact ⟨7, 6, 9, 8, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, h4a, h4b⟩
    · rcases h4_in b4 hb4_mem with rfl | rfl | rfl | rfl
      · exact ⟨6, 7, 8, 9, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, h4b, h4a⟩
      · exact ⟨7, 6, 8, 9, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, h4b, h4a⟩
      · exact absurd rfl hab4
      · exact absurd ⟨h4a, h4b⟩ hnot_both89
    · rcases h4_in b4 hb4_mem with rfl | rfl | rfl | rfl
      · exact ⟨6, 7, 9, 8, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, h4b, h4a⟩
      · exact ⟨7, 6, 9, 8, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, h4b, h4a⟩
      · exact absurd ⟨h4b, h4a⟩ hnot_both89
      · exact absurd rfl hab4
  obtain ⟨u6, u7, u8, u9, hu67, hu89, h4u6, h4u8⟩ := hex_u68
  have h2u6 : G'.Adj 2 u6 := (hG2 u6).mpr (by rcases hu67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
  have h2u7 : G'.Adj 2 u7 := (hG2 u7).mpr (by rcases hu67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
  have h3u8 : G'.Adj 3 u8 := (hG3 u8).mpr (by rcases hu89 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
  have h3u9 : G'.Adj 3 u9 := (hG3 u9).mpr (by rcases hu89 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
  have hno_u67 : ¬ G'.Adj u6 u7 := by rcases hu67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hno67; exact fun h => hno67 h.symm
  have hno_u89 : ¬ G'.Adj u8 u9 := by rcases hu89 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hno89; exact fun h => hno89 h.symm
  have hno_u6u8 : ¬ G'.Adj u6 u8 := fun h => not_triangle htri' h4u6 h4u8 h
  -- Vertex 5 must connect to u7 and u9
  have h5_1 : G'.Adj 5 1 := ((hG1 5).mpr (Or.inr (Or.inr rfl))).symm
  have hno5u6 : ¬ G'.Adj 5 u6 := fun h =>
    hnoC4' 1 4 u6 5 (by rcases hu67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) (by decide)
      h4_1.symm h4u6 h.symm h5_1
  have hno5u8 : ¬ G'.Adj 5 u8 := fun h =>
    hnoC4' 1 4 u8 5 (by rcases hu89 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) (by decide)
      h4_1.symm h4u8 h.symm h5_1
  have hN5_sub : (G'.neighborFinset 5).erase 1 ⊆ {u7, u9} := by
    intro w hw
    obtain ⟨hw1, hwadj⟩ := Finset.mem_erase.mp hw
    have h5w : G'.Adj 5 w := (G'.mem_neighborFinset 5 w).mp hwadj
    have hw_not_small : w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 9 := by
      fin_cases w
      · exact absurd ((hG0 5).mp h5w.symm) (by decide)
      · exact absurd rfl hw1
      · exact absurd ((hG2 5).mp h5w.symm) (by decide)
      · exact absurd ((hG3 5).mp h5w.symm) (by decide)
      · exact absurd h5w.symm hno45
      · exact absurd h5w (G'.loopless.irrefl 5)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    have hw_u : w = u6 ∨ w = u7 ∨ w = u8 ∨ w = u9 := by
      rcases hw_not_small with rfl | rfl | rfl | rfl
      · rcases hu67 with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · rcases hu67 with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
      · rcases hu89 with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rcases hu89 with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inr (Or.inl rfl))
    rcases hw_u with rfl | rfl | rfl | rfl
    · exact absurd h5w hno5u6
    · simp
    · exact absurd h5w hno5u8
    · simp
  have hcard5 : ((G'.neighborFinset 5).erase 1).card = 2 := by
    rw [Finset.card_erase_of_mem ((G'.mem_neighborFinset 5 1).mpr h5_1),
      G'.card_neighborFinset_eq_degree, hdeg' 5]
  have hN5_eq : (G'.neighborFinset 5).erase 1 = {u7, u9} :=
    Finset.eq_of_subset_of_card_le hN5_sub
      (by rw [hcard5]; rcases hu67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hu89 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
  have h5u7_m : u7 ∈ (G'.neighborFinset 5).erase 1 := by rw [hN5_eq]; simp
  have h5u9_m : u9 ∈ (G'.neighborFinset 5).erase 1 := by rw [hN5_eq]; simp
  have h5u7 : G'.Adj 5 u7 := (G'.mem_neighborFinset 5 u7).mp (Finset.mem_erase.mp h5u7_m).2
  have h5u9 : G'.Adj 5 u9 := (G'.mem_neighborFinset 5 u9).mp (Finset.mem_erase.mp h5u9_m).2
  -- Vertex u6's 3rd neighbor must be u9
  have hcard_u6 : (((G'.neighborFinset u6).erase 2).erase 4).card = 1 := by
    have hm2 : (2 : Fin 10) ∈ G'.neighborFinset u6 := (G'.mem_neighborFinset u6 2).mpr h2u6.symm
    have hm4 : (4 : Fin 10) ∈ (G'.neighborFinset u6).erase 2 :=
      Finset.mem_erase.mpr ⟨by decide, (G'.mem_neighborFinset u6 4).mpr h4u6.symm⟩
    rw [Finset.card_erase_of_mem hm4, Finset.card_erase_of_mem hm2,
      G'.card_neighborFinset_eq_degree, hdeg' u6]
  obtain ⟨w6, hw6_eq⟩ := card_eq_one_ex hcard_u6
  have hw6_mem : w6 ∈ ((G'.neighborFinset u6).erase 2).erase 4 := by rw [hw6_eq]; simp
  have hw6_ne4 : w6 ≠ 4 := (Finset.mem_erase.mp hw6_mem).1
  have hw6_ne2 : w6 ≠ 2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hw6_mem).2).1
  have hu6w6 : G'.Adj u6 w6 :=
    (G'.mem_neighborFinset u6 w6).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw6_mem).2).2
  have hw6_is_u9 : w6 = u9 := by
    rcases hu67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hu89 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases w6
    all_goals first
      | rfl
      | exact absurd rfl hw6_ne2
      | exact absurd rfl hw6_ne4
      | exact absurd hu6w6 (G'.loopless.irrefl _)
      | exact absurd hu6w6 hno_u67
      | exact absurd hu6w6 hno_u6u8
      | exact absurd hu6w6.symm hno5u6
      | exact absurd ((hG0 _).mp hu6w6.symm) (by decide)
      | exact absurd ((hG1 _).mp hu6w6.symm) (by decide)
      | exact absurd ((hG3 _).mp hu6w6.symm) (by decide)
  have hu6u9 : G'.Adj u6 u9 := hw6_is_u9 ▸ hu6w6
  -- Vertex u8's 3rd neighbor must be u7
  have hcard_u8 : (((G'.neighborFinset u8).erase 3).erase 4).card = 1 := by
    have hm3 : (3 : Fin 10) ∈ G'.neighborFinset u8 := (G'.mem_neighborFinset u8 3).mpr h3u8.symm
    have hm4 : (4 : Fin 10) ∈ (G'.neighborFinset u8).erase 3 :=
      Finset.mem_erase.mpr ⟨by decide, (G'.mem_neighborFinset u8 4).mpr h4u8.symm⟩
    rw [Finset.card_erase_of_mem hm4, Finset.card_erase_of_mem hm3,
      G'.card_neighborFinset_eq_degree, hdeg' u8]
  obtain ⟨w8, hw8_eq⟩ := card_eq_one_ex hcard_u8
  have hw8_mem : w8 ∈ ((G'.neighborFinset u8).erase 3).erase 4 := by rw [hw8_eq]; simp
  have hw8_ne4 : w8 ≠ 4 := (Finset.mem_erase.mp hw8_mem).1
  have hw8_ne3 : w8 ≠ 3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hw8_mem).2).1
  have hu8w8 : G'.Adj u8 w8 :=
    (G'.mem_neighborFinset u8 w8).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw8_mem).2).2
  have hw8_is_u7 : w8 = u7 := by
    rcases hu67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hu89 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases w8
    all_goals first
      | rfl
      | exact absurd rfl hw8_ne3
      | exact absurd rfl hw8_ne4
      | exact absurd hu8w8 (G'.loopless.irrefl _)
      | exact absurd hu8w8 hno_u89
      | exact absurd hu8w8.symm hno_u6u8
      | exact absurd hu8w8.symm hno5u8
      | exact absurd ((hG0 _).mp hu8w8.symm) (by decide)
      | exact absurd ((hG1 _).mp hu8w8.symm) (by decide)
      | exact absurd ((hG2 _).mp hu8w8.symm) (by decide)
  have hu8u7 : G'.Adj u8 u7 := hw8_is_u7 ▸ hu8w8
  -- Build exact Petersen bijection phi : Fin 10 ≃ Fin 10
  let pfun : Fin 10 → Fin 10 := fun i => match i.val with
    | 0 => 0 | 1 => 1 | 2 => 4 | 3 => u6 | 4 => 2
    | 5 => 3 | 6 => 5 | 7 => u8 | 8 => u9 | _ => u7
  have hpfun_inj : Function.Injective pfun := by
    rcases hu67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hu89 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (intro i j hij; dsimp only [pfun] at hij; revert i j hij; decide)
  let phi : Fin 10 ≃ Fin 10 := Equiv.ofBijective pfun (Finite.injective_iff_bijective.mp hpfun_inj)
  -- Helper: any 3 distinct neighbors determine the exact neighborFinset
  have exact_nb : ∀ (x a b c : Fin 10), a ≠ b → a ≠ c → b ≠ c →
      G'.Adj x a → G'.Adj x b → G'.Adj x c →
      ∀ y, G'.Adj x y ↔ y = a ∨ y = b ∨ y = c := by
    intro x a b c hab hac hbc hxa hxb hxc y
    have hsub : ({a, b, c} : Finset (Fin 10)) ⊆ G'.neighborFinset x := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl | rfl
      · exact hxa
      · exact hxb
      · exact hxc
    have hcard : ({a, b, c} : Finset (Fin 10)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
    have heq : ({a, b, c} : Finset (Fin 10)) = G'.neighborFinset x :=
      Finset.eq_of_subset_of_card_le hsub (by rw [G'.card_neighborFinset_eq_degree, hdeg' x, hcard])
    rw [← G'.mem_neighborFinset, ← heq]
    simp only [Finset.mem_insert, Finset.mem_singleton]
  have hpet_adj : ∀ i j : Fin 10, G'.Adj (phi i) (phi j) ↔ petersenAdj i j = true := by
    have hnb4 := exact_nb 4 1 u6 u8
      (by rcases hu67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
      (by rcases hu89 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
      (by rcases hu67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hu89 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
      h4_1 h4u6 h4u8
    have hnb5 := exact_nb 5 1 u7 u9
      (by rcases hu67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
      (by rcases hu89 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
      (by rcases hu67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hu89 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
      h5_1 h5u7 h5u9
    have hnbu6 := exact_nb u6 2 4 u9
      (by decide)
      (by rcases hu89 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
      (by rcases hu89 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
      h2u6.symm h4u6.symm hu6u9
    have hnbu7 := exact_nb u7 2 5 u8
      (by decide)
      (by rcases hu89 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
      (by rcases hu89 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
      h2u7.symm h5u7.symm hu8u7.symm
    have hnbu8 := exact_nb u8 3 4 u7
      (by decide)
      (by rcases hu67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
      (by rcases hu67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
      h3u8.symm h4u8.symm hu8u7
    have hnbu9 := exact_nb u9 3 5 u6
      (by decide)
      (by rcases hu67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
      (by rcases hu67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
      h3u9.symm h5u9.symm hu6u9.symm
    intro i j
    fin_cases i
    · change G'.Adj 0 (pfun j) ↔ _; rw [hG0]; dsimp only [pfun]; rcases hu67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hu89 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert j <;> decide
    · change G'.Adj 1 (pfun j) ↔ _; rw [hG1]; dsimp only [pfun]; rcases hu67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hu89 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert j <;> decide
    · change G'.Adj 4 (pfun j) ↔ _; rw [hnb4]; dsimp only [pfun]; rcases hu67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hu89 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert j <;> decide
    · change G'.Adj u6 (pfun j) ↔ _; rw [hnbu6]; dsimp only [pfun]; rcases hu67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hu89 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert j <;> decide
    · change G'.Adj 2 (pfun j) ↔ _; rw [hG2]; dsimp only [pfun]; rcases hu67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hu89 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert j <;> decide
    · change G'.Adj 3 (pfun j) ↔ _; rw [hG3]; dsimp only [pfun]; rcases hu67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hu89 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert j <;> decide
    · change G'.Adj 5 (pfun j) ↔ _; rw [hnb5]; dsimp only [pfun]; rcases hu67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hu89 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert j <;> decide
    · change G'.Adj u8 (pfun j) ↔ _; rw [hnbu8]; dsimp only [pfun]; rcases hu67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hu89 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert j <;> decide
    · change G'.Adj u9 (pfun j) ↔ _; rw [hnbu9]; dsimp only [pfun]; rcases hu67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hu89 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert j <;> decide
    · change G'.Adj u7 (pfun j) ↔ _; rw [hnbu7]; dsimp only [pfun]; rcases hu67 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hu89 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert j <;> decide
  let ef : Fin 10 ≃ Fin 10 := phi.trans e
  have hG_pet : ∀ i j : Fin 10, G.Adj (ef i) (ef j) ↔ petersenAdj i j = true := hpet_adj
  refine ⟨ef.toEmbedding, ?_⟩
  ext x
  induction x using Sym2.ind with
  | h a b =>
    rw [SimpleGraph.mem_edgeFinset, Finset.mem_map]
    constructor
    · intro hab
      refine ⟨s(ef.symm a, ef.symm b), ?_, ?_⟩
      · have hp : petersenAdj (ef.symm a) (ef.symm b) = true := by
          rw [← hG_pet]
          simpa using hab
        exact petersen_mem_finset (ef.symm a) (ef.symm b) hp
      · change s(ef (ef.symm a), ef (ef.symm b)) = s(a, b)
        simp
    · rintro ⟨y, hy, hyx⟩
      induction y using Sym2.ind with
      | h i j =>
        change s(ef i, ef j) = s(a, b) at hyx
        have hp : petersenAdj i j = true := petersen_of_mem_finset i j hy
        have hij : G.Adj (ef i) (ef j) := (hG_pet i j).mpr hp
        rcases Sym2.eq_iff.mp hyx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hij
        · exact hij.symm

/- Case n = 10, Branch B (Has a 4-cycle -> Tait 3-edge-colorable) -/

private def pair5 (b : Fin 10) : Fin 10 × Fin 10 :=
  match b.val with
  | 0 => (5, 6)
  | 1 => (5, 7)
  | 2 => (5, 8)
  | 3 => (5, 9)
  | 4 => (6, 7)
  | 5 => (6, 8)
  | 6 => (6, 9)
  | 7 => (7, 8)
  | 8 => (7, 9)
  | _ => (8, 9)

private lemma pair5_ge5 : ∀ b : Fin 10, 5 ≤ (pair5 b).1.val ∧ 5 ≤ (pair5 b).2.val := by
  decide

private lemma exists_pair5_fin : ∀ u v : Fin 10, 5 ≤ u.val → 5 ≤ v.val → u ≠ v →
    ∃ b : Fin 10, ∀ x : Fin 10, (x = u ∨ x = v) ↔ (x = (pair5 b).1 ∨ x = (pair5 b).2) := by
  decide

private def mkAdj10 (c2 n4 e3a e3b : ℕ)
    (b56 b57 b58 b59 b67 b68 b69 b78 b79 b89 : Bool) (u v : Fin 10) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  if a == 0 then b == 1 || b == 2 || b == 3
  else if a == 1 then b == 4 || b == 5
  else if a == 2 then b == 4 || b == c2
  else if a == 3 then (b == 4 && n4 == 3) || b == e3a || b == e3b
  else if a == 4 then b == n4
  else if a == 5 && b == 6 then b56
  else if a == 5 && b == 7 then b57
  else if a == 5 && b == 8 then b58
  else if a == 5 && b == 9 then b59
  else if a == 6 && b == 7 then b67
  else if a == 6 && b == 8 then b68
  else if a == 6 && b == 9 then b69
  else if a == 7 && b == 8 then b78
  else if a == 7 && b == 9 then b79
  else if a == 8 && b == 9 then b89
  else false

private lemma mkAdj10_sym (c2 n4 e3a e3b : ℕ)
    (b56 b57 b58 b59 b67 b68 b69 b78 b79 b89 : Bool) (u v : Fin 10) :
    mkAdj10 c2 n4 e3a e3b b56 b57 b58 b59 b67 b68 b69 b78 b79 b89 u v =
    mkAdj10 c2 n4 e3a e3b b56 b57 b58 b59 b67 b68 b69 b78 b79 b89 v u := by
  dsimp only [mkAdj10]
  rw [Nat.min_comm, Nat.max_comm]

private lemma mkAdj10_diag (c2 n4 e3a e3b : ℕ) (hc2 : 5 ≤ c2) (hn4 : n4 = 3 ∨ 6 ≤ n4)
    (he3a : 5 ≤ e3a) (he3b : 5 ≤ e3b)
    (b56 b57 b58 b59 b67 b68 b69 b78 b79 b89 : Bool) (u : Fin 10) :
    mkAdj10 c2 n4 e3a e3b b56 b57 b58 b59 b67 b68 b69 b78 b79 b89 u u = false := by
  dsimp only [mkAdj10]
  fin_cases u <;> simp <;> omega

private def mask10 (b56 b57 b58 b59 b67 b68 b69 b78 b79 b89 : Bool) : ℕ :=
  b56.toNat + 2 * b57.toNat + 4 * b58.toNat + 8 * b59.toNat + 16 * b67.toNat +
  32 * b68.toNat + 64 * b69.toNat + 128 * b78.toNat + 256 * b79.toNat + 512 * b89.toNat

private def color10B1b (idx3 m : ℕ) (u v : Fin 10) : Fin 3 :=
  let a := min u.val v.val
  let b := max u.val v.val
  match idx3, m with
  | 7, 824 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 4 => 2 | 3, 7 => 1 | 5, 9 => 1 | 6, 7 => 2 | 6, 8 => 1 | 8, 9 => 2 | _, _ => 0
  | 8, 724 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 4 => 2 | 3, 7 => 1 | 5, 8 => 1 | 6, 7 => 2 | 6, 9 => 1 | 8, 9 => 2 | _, _ => 0
  | 9, 482 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 4 => 2 | 3, 9 => 1 | 5, 7 => 1 | 6, 8 => 1 | 6, 9 => 2 | 7, 8 => 2 | _, _ => 0
  | _, _ => 0

private def color10B2a (idx3 m : ℕ) (u v : Fin 10) : Fin 3 :=
  let a := min u.val v.val
  let b := max u.val v.val
  match idx3, m with
  | 2, 492 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 4 => 2 | 3, 7 => 1 | 5, 9 => 1 | 6, 8 => 1 | 6, 9 => 2 | 7, 8 => 2 | _, _ => 0
  | 3, 730 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 4 => 2 | 3, 8 => 1 | 5, 7 => 1 | 6, 7 => 2 | 6, 9 => 1 | 8, 9 => 2 | _, _ => 0
  | 4, 822 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 4 => 2 | 3, 9 => 1 | 5, 7 => 1 | 6, 7 => 2 | 6, 8 => 1 | 8, 9 => 2 | _, _ => 0
  | _, _ => 0

private def color10B2b (idx3 m : ℕ) (u v : Fin 10) : Fin 3 :=
  let a := min u.val v.val
  let b := max u.val v.val
  match idx3, m with
  | 2, 488 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 4 => 2 | 3, 5 => 1 | 6, 8 => 1 | 6, 9 => 2 | 7, 8 => 2 | 7, 9 => 1 | _, _ => 0
  | 2, 728 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 6 => 2 | 3, 5 => 1 | 4, 7 => 2 | 6, 9 => 1 | 7, 8 => 1 | 8, 9 => 2 | _, _ => 0
  | 2, 824 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 6 => 2 | 3, 5 => 1 | 4, 7 => 2 | 6, 8 => 1 | 7, 9 => 1 | 8, 9 => 2 | _, _ => 0
  | 3, 484 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 4 => 2 | 3, 5 => 1 | 6, 8 => 1 | 6, 9 => 2 | 7, 8 => 2 | 7, 9 => 1 | _, _ => 0
  | 3, 724 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 6 => 2 | 3, 5 => 1 | 4, 7 => 2 | 6, 9 => 1 | 7, 8 => 1 | 8, 9 => 2 | _, _ => 0
  | 3, 820 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 6 => 2 | 3, 5 => 1 | 4, 7 => 2 | 6, 8 => 1 | 7, 9 => 1 | 8, 9 => 2 | _, _ => 0
  | 5, 460 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 4 => 2 | 3, 6 => 1 | 5, 8 => 1 | 6, 9 => 2 | 7, 8 => 2 | 7, 9 => 1 | _, _ => 0
  | 5, 714 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 6 => 2 | 3, 6 => 1 | 4, 7 => 2 | 5, 9 => 1 | 7, 8 => 1 | 8, 9 => 2 | _, _ => 0
  | 5, 838 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 6 => 2 | 3, 6 => 1 | 4, 7 => 2 | 5, 8 => 1 | 7, 9 => 1 | 8, 9 => 2 | _, _ => 0
  | 6, 428 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 4 => 2 | 3, 6 => 1 | 5, 9 => 1 | 6, 8 => 2 | 7, 8 => 1 | 7, 9 => 2 | _, _ => 0
  | 6, 682 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 6 => 2 | 3, 6 => 1 | 4, 7 => 2 | 5, 9 => 1 | 7, 8 => 1 | 8, 9 => 2 | _, _ => 0
  | 6, 806 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 6 => 2 | 3, 6 => 1 | 4, 7 => 2 | 5, 8 => 1 | 7, 9 => 1 | 8, 9 => 2 | _, _ => 0
  | 7, 364 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 4 => 2 | 3, 7 => 1 | 5, 8 => 1 | 6, 8 => 2 | 6, 9 => 1 | 7, 9 => 2 | _, _ => 0
  | 7, 809 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 6 => 2 | 3, 7 => 1 | 4, 7 => 2 | 5, 9 => 1 | 6, 8 => 1 | 8, 9 => 2 | _, _ => 0
  | 7, 837 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 6 => 2 | 3, 7 => 1 | 4, 7 => 2 | 5, 8 => 1 | 6, 9 => 1 | 8, 9 => 2 | _, _ => 0
  | 8, 236 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 4 => 2 | 3, 7 => 1 | 5, 9 => 1 | 6, 8 => 1 | 6, 9 => 2 | 7, 8 => 2 | _, _ => 0
  | 8, 681 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 6 => 2 | 3, 7 => 1 | 4, 7 => 2 | 5, 9 => 1 | 6, 8 => 1 | 8, 9 => 2 | _, _ => 0
  | 8, 709 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 6 => 2 | 3, 7 => 1 | 4, 7 => 2 | 5, 8 => 1 | 6, 9 => 1 | 8, 9 => 2 | _, _ => 0
  | 9, 220 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 4 => 2 | 3, 9 => 1 | 5, 8 => 1 | 6, 7 => 1 | 6, 9 => 2 | 7, 8 => 2 | _, _ => 0
  | 9, 234 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 4 => 2 | 3, 9 => 1 | 5, 7 => 1 | 6, 8 => 1 | 6, 9 => 2 | 7, 8 => 2 | _, _ => 0
  | 9, 316 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 4 => 2 | 3, 9 => 1 | 5, 8 => 1 | 6, 7 => 1 | 6, 8 => 2 | 7, 9 => 2 | _, _ => 0
  | 9, 358 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 4 => 2 | 3, 8 => 1 | 5, 7 => 1 | 6, 8 => 2 | 6, 9 => 1 | 7, 9 => 2 | _, _ => 0
  | 9, 425 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 4 => 2 | 3, 9 => 1 | 5, 6 => 1 | 6, 8 => 2 | 7, 8 => 1 | 7, 9 => 2 | _, _ => 0
  | 9, 453 => match a, b with | 0, 2 => 1 | 0, 3 => 2 | 1, 4 => 1 | 1, 5 => 2 | 2, 4 => 2 | 3, 8 => 1 | 5, 6 => 1 | 6, 9 => 2 | 7, 8 => 2 | 7, 9 => 1 | _, _ => 0
  | _, _ => 0

private lemma color10B1b_sym (idx3 m : ℕ) (u v : Fin 10) :
    color10B1b idx3 m u v = color10B1b idx3 m v u := by
  dsimp only [color10B1b]; rw [Nat.min_comm, Nat.max_comm]

private lemma color10B2a_sym (idx3 m : ℕ) (u v : Fin 10) :
    color10B2a idx3 m u v = color10B2a idx3 m v u := by
  dsimp only [color10B2a]; rw [Nat.min_comm, Nat.max_comm]

private lemma color10B2b_sym (idx3 m : ℕ) (u v : Fin 10) :
    color10B2b idx3 m u v = color10B2b idx3 m v u := by
  dsimp only [color10B2b]; rw [Nat.min_comm, Nat.max_comm]

private def base10 (c2 n4 e3a e3b v : ℕ) : ℕ :=
  (v == 5).toNat + (v == c2).toNat + (v == e3a || v == e3b).toNat + (v == n4).toNat

private def check10NoSol (c2 n4 e3a e3b : ℕ) : Bool :=
  let b5 := base10 c2 n4 e3a e3b 5
  let b6 := base10 c2 n4 e3a e3b 6
  let b7 := base10 c2 n4 e3a e3b 7
  let b8 := base10 c2 n4 e3a e3b 8
  let b9 := base10 c2 n4 e3a e3b 9
  allBool fun b56 => allBool fun b57 => allBool fun b58 => allBool fun b59 =>
    if b5 + b56.toNat + b57.toNat + b58.toNat + b59.toNat != 3 then true
    else allBool fun b67 => allBool fun b68 => allBool fun b69 =>
      if b6 + b56.toNat + b67.toNat + b68.toNat + b69.toNat != 3 then true
      else allBool fun b78 => allBool fun b79 =>
        if b7 + b57.toNat + b67.toNat + b78.toNat + b79.toNat != 3 then true
        else allBool fun b89 =>
          if b8 + b58.toNat + b68.toNat + b78.toNat + b89.toNat != 3 then true
          else if b9 + b59.toNat + b69.toNat + b79.toNat + b89.toNat != 3 then true
          else !triFreeFin 10 (mkAdj10 c2 n4 e3a e3b b56 b57 b58 b59 b67 b68 b69 b78 b79 b89)

private def check10Body (c2 n4 e3a e3b : ℕ) (colFn : ℕ → Fin 10 → Fin 10 → Fin 3) : Bool :=
  let b5 := base10 c2 n4 e3a e3b 5
  let b6 := base10 c2 n4 e3a e3b 6
  let b7 := base10 c2 n4 e3a e3b 7
  let b8 := base10 c2 n4 e3a e3b 8
  let b9 := base10 c2 n4 e3a e3b 9
  allBool fun b56 => allBool fun b57 => allBool fun b58 => allBool fun b59 =>
    if b5 + b56.toNat + b57.toNat + b58.toNat + b59.toNat != 3 then true
    else allBool fun b67 => allBool fun b68 => allBool fun b69 =>
      if b6 + b56.toNat + b67.toNat + b68.toNat + b69.toNat != 3 then true
      else allBool fun b78 => allBool fun b79 =>
        if b7 + b57.toNat + b67.toNat + b78.toNat + b79.toNat != 3 then true
        else allBool fun b89 =>
          if b8 + b58.toNat + b68.toNat + b78.toNat + b89.toNat != 3 then true
          else if b9 + b59.toNat + b69.toNat + b79.toNat + b89.toNat != 3 then true
          else
            let adj := mkAdj10 c2 n4 e3a e3b b56 b57 b58 b59 b67 b68 b69 b78 b79 b89
            if !triFreeFin 10 adj then true
            else taitOkFin 10 adj (colFn (mask10 b56 b57 b58 b59 b67 b68 b69 b78 b79 b89))

private lemma degCount10_eq (c2 n4 e3a e3b : ℕ)
    (b56 b57 b58 b59 b67 b68 b69 b78 b79 b89 : Bool) :
    let adj := mkAdj10 c2 n4 e3a e3b b56 b57 b58 b59 b67 b68 b69 b78 b79 b89
    degCount adj 5 = base10 c2 n4 e3a e3b 5 + b56.toNat + b57.toNat + b58.toNat + b59.toNat ∧
    degCount adj 6 = base10 c2 n4 e3a e3b 6 + b56.toNat + b67.toNat + b68.toNat + b69.toNat ∧
    degCount adj 7 = base10 c2 n4 e3a e3b 7 + b57.toNat + b67.toNat + b78.toNat + b79.toNat ∧
    degCount adj 8 = base10 c2 n4 e3a e3b 8 + b58.toNat + b68.toNat + b78.toNat + b89.toNat ∧
    degCount adj 9 = base10 c2 n4 e3a e3b 9 + b59.toNat + b69.toNat + b79.toNat + b89.toNat := by
  intro adj
  have hfin : List.finRange 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [degCount, filter_length_eq_sum, hfin]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    change 0 + (1 + ((5 == c2).toNat + ((5 == e3a || 5 == e3b).toNat + ((5 == n4).toNat +
      (0 + (b56.toNat + (b57.toNat + (b58.toNat + (b59.toNat + 0))))))))) =
      1 + (5 == c2).toNat + (5 == e3a || 5 == e3b).toNat + (5 == n4).toNat +
      b56.toNat + b57.toNat + b58.toNat + b59.toNat
    omega
  · rw [degCount, filter_length_eq_sum, hfin]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    change 0 + (0 + ((6 == c2).toNat + ((6 == e3a || 6 == e3b).toNat + ((6 == n4).toNat +
      (b56.toNat + (0 + (b67.toNat + (b68.toNat + (b69.toNat + 0))))))))) =
      0 + (6 == c2).toNat + (6 == e3a || 6 == e3b).toNat + (6 == n4).toNat +
      b56.toNat + b67.toNat + b68.toNat + b69.toNat
    omega
  · rw [degCount, filter_length_eq_sum, hfin]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    change 0 + (0 + ((7 == c2).toNat + ((7 == e3a || 7 == e3b).toNat + ((7 == n4).toNat +
      (b57.toNat + (b67.toNat + (0 + (b78.toNat + (b79.toNat + 0))))))))) =
      0 + (7 == c2).toNat + (7 == e3a || 7 == e3b).toNat + (7 == n4).toNat +
      b57.toNat + b67.toNat + b78.toNat + b79.toNat
    omega
  · rw [degCount, filter_length_eq_sum, hfin]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    change 0 + (0 + ((8 == c2).toNat + ((8 == e3a || 8 == e3b).toNat + ((8 == n4).toNat +
      (b58.toNat + (b68.toNat + (b78.toNat + (0 + (b89.toNat + 0))))))))) =
      0 + (8 == c2).toNat + (8 == e3a || 8 == e3b).toNat + (8 == n4).toNat +
      b58.toNat + b68.toNat + b78.toNat + b89.toNat
    omega
  · rw [degCount, filter_length_eq_sum, hfin]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    change 0 + (0 + ((9 == c2).toNat + ((9 == e3a || 9 == e3b).toNat + ((9 == n4).toNat +
      (b59.toNat + (b69.toNat + (b79.toNat + (b89.toNat + (0 + 0))))))))) =
      0 + (9 == c2).toNat + (9 == e3a || 9 == e3b).toNat + (9 == n4).toNat +
      b59.toNat + b69.toNat + b79.toNat + b89.toNat
    omega

private lemma check10NoSol_sound {c2 n4 e3a e3b : ℕ}
    (h : check10NoSol c2 n4 e3a e3b = true)
    (b56 b57 b58 b59 b67 b68 b69 b78 b79 b89 : Bool)
    (h5 : base10 c2 n4 e3a e3b 5 + b56.toNat + b57.toNat + b58.toNat + b59.toNat = 3)
    (h6 : base10 c2 n4 e3a e3b 6 + b56.toNat + b67.toNat + b68.toNat + b69.toNat = 3)
    (h7 : base10 c2 n4 e3a e3b 7 + b57.toNat + b67.toNat + b78.toNat + b79.toNat = 3)
    (h8 : base10 c2 n4 e3a e3b 8 + b58.toNat + b68.toNat + b78.toNat + b89.toNat = 3)
    (h9 : base10 c2 n4 e3a e3b 9 + b59.toNat + b69.toNat + b79.toNat + b89.toNat = 3)
    (htri : triFreeFin 10 (mkAdj10 c2 n4 e3a e3b b56 b57 b58 b59 b67 b68 b69 b78 b79 b89) = true) :
    False := by
  dsimp only [check10NoSol] at h
  have h1 := allBool_sound (allBool_sound (allBool_sound (allBool_sound h b56) b57) b58) b59
  rw [if_neg (by simp [h5])] at h1
  have h2 := allBool_sound (allBool_sound (allBool_sound h1 b67) b68) b69
  rw [if_neg (by simp [h6])] at h2
  have h3 := allBool_sound (allBool_sound h2 b78) b79
  rw [if_neg (by simp [h7])] at h3
  have h4 := allBool_sound h3 b89
  rw [if_neg (by simp [h8]), if_neg (by simp [h9])] at h4
  simp [htri] at h4

private lemma check10Body_sound {c2 n4 e3a e3b : ℕ} {colFn : ℕ → Fin 10 → Fin 10 → Fin 3}
    (h : check10Body c2 n4 e3a e3b colFn = true)
    (b56 b57 b58 b59 b67 b68 b69 b78 b79 b89 : Bool)
    (h5 : base10 c2 n4 e3a e3b 5 + b56.toNat + b57.toNat + b58.toNat + b59.toNat = 3)
    (h6 : base10 c2 n4 e3a e3b 6 + b56.toNat + b67.toNat + b68.toNat + b69.toNat = 3)
    (h7 : base10 c2 n4 e3a e3b 7 + b57.toNat + b67.toNat + b78.toNat + b79.toNat = 3)
    (h8 : base10 c2 n4 e3a e3b 8 + b58.toNat + b68.toNat + b78.toNat + b89.toNat = 3)
    (h9 : base10 c2 n4 e3a e3b 9 + b59.toNat + b69.toNat + b79.toNat + b89.toNat = 3)
    (htri : triFreeFin 10 (mkAdj10 c2 n4 e3a e3b b56 b57 b58 b59 b67 b68 b69 b78 b79 b89) = true) :
    taitOkFin 10 (mkAdj10 c2 n4 e3a e3b b56 b57 b58 b59 b67 b68 b69 b78 b79 b89)
      (colFn (mask10 b56 b57 b58 b59 b67 b68 b69 b78 b79 b89)) = true := by
  dsimp only [check10Body] at h
  have h1 := allBool_sound (allBool_sound (allBool_sound (allBool_sound h b56) b57) b58) b59
  rw [if_neg (by simp [h5])] at h1
  have h2 := allBool_sound (allBool_sound (allBool_sound h1 b67) b68) b69
  rw [if_neg (by simp [h6])] at h2
  have h3 := allBool_sound (allBool_sound h2 b78) b79
  rw [if_neg (by simp [h7])] at h3
  have h4 := allBool_sound h3 b89
  rw [if_neg (by simp [h8]), if_neg (by simp [h9]), if_neg (by simp [htri])] at h4
  exact h4

private lemma checkB1aFast_eq :
    allFin 5 (fun v3 => check10NoSol 5 3 (v3.val + 5) (v3.val + 5)) = true := by
  decide +kernel

private lemma checkB2aFast_eq :
    allFin 5 (fun v3 => check10Body 6 3 (v3.val + 5) (v3.val + 5) (color10B2a v3.val)) = true := by
  decide +kernel

private lemma checkB1bFast_eq :
    allFin 10 (fun idx3 =>
      let p := pair5 idx3
      check10Body 5 6 p.1.val p.2.val (color10B1b idx3.val)) = true := by
  decide +kernel

private lemma checkB2bFast_eq :
    allFin 10 (fun idx3 =>
      let p := pair5 idx3
      check10Body 6 7 p.1.val p.2.val (color10B2b idx3.val)) = true := by
  decide +kernel

private lemma branchB_finish (G' : SimpleGraph (Fin 10)) [DecidableRel G'.Adj]
    (hdeg' : ∀ v, G'.degree v = 3) (htri' : G'.CliqueFree 3)
    (c2 n4 : Fin 10) (hc2 : c2 = 5 ∨ c2 = 6)
    (hn4 : (c2 = 5 ∧ (n4 = 3 ∨ n4 = 6)) ∨ (c2 = 6 ∧ (n4 = 3 ∨ n4 = 7)))
    (hG0 : ∀ v : Fin 10, G'.Adj 0 v ↔ v = 1 ∨ v = 2 ∨ v = 3)
    (hG1 : ∀ v : Fin 10, G'.Adj 1 v ↔ v = 0 ∨ v = 4 ∨ v = 5)
    (hG2 : ∀ v : Fin 10, G'.Adj 2 v ↔ v = 0 ∨ v = 4 ∨ v = c2)
    (hG4 : ∀ v : Fin 10, G'.Adj 4 v ↔ v = 1 ∨ v = 2 ∨ v = n4) :
    ∃ c : Sym2 (Fin 10) → Fin 3, ∀ v, Set.InjOn c ↑(G'.incidenceFinset v) := by
  let b56 := decide (G'.Adj 5 6)
  let b57 := decide (G'.Adj 5 7)
  let b58 := decide (G'.Adj 5 8)
  let b59 := decide (G'.Adj 5 9)
  let b67 := decide (G'.Adj 6 7)
  let b68 := decide (G'.Adj 6 8)
  let b69 := decide (G'.Adj 6 9)
  let b78 := decide (G'.Adj 7 8)
  let b79 := decide (G'.Adj 7 9)
  let b89 := decide (G'.Adj 8 9)
  have h3_0 : G'.Adj 3 0 := ((hG0 3).mpr (Or.inr (Or.inr rfl))).symm
  have hno31 : ¬ G'.Adj 3 1 := fun h => not_triangle htri' ((hG0 1).mpr (Or.inl rfl)) ((hG0 3).mpr (Or.inr (Or.inr rfl))) h.symm
  have hno32 : ¬ G'.Adj 3 2 := fun h => not_triangle htri' ((hG0 2).mpr (Or.inr (Or.inl rfl))) ((hG0 3).mpr (Or.inr (Or.inr rfl))) h.symm
  by_cases hn43 : n4 = 3
  · -- n4 = 3: vertex 3 has neighbors 0, 4, and one v3 in {5,6,7,8,9}
    subst hn43
    have h3_4 : G'.Adj 3 4 := ((hG4 3).mpr (Or.inr (Or.inr rfl))).symm
    have hcard3 : (((G'.neighborFinset 3).erase 0).erase 4).card = 1 := by
      have hm0 : (0 : Fin 10) ∈ G'.neighborFinset 3 := (G'.mem_neighborFinset 3 0).mpr h3_0
      have hm4 : (4 : Fin 10) ∈ (G'.neighborFinset 3).erase 0 :=
        Finset.mem_erase.mpr ⟨by decide, (G'.mem_neighborFinset 3 4).mpr h3_4⟩
      rw [Finset.card_erase_of_mem hm4, Finset.card_erase_of_mem hm0,
        G'.card_neighborFinset_eq_degree, hdeg' 3]
    obtain ⟨w3, hw3_eq⟩ := card_eq_one_ex hcard3
    have hw3_mem : w3 ∈ ((G'.neighborFinset 3).erase 0).erase 4 := by rw [hw3_eq]; simp
    have hw3_ne4 : w3 ≠ 4 := (Finset.mem_erase.mp hw3_mem).1
    have hw3_ne0 : w3 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hw3_mem).2).1
    have h3w3 : G'.Adj 3 w3 :=
      (G'.mem_neighborFinset 3 w3).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw3_mem).2).2
    have hw3_ge5 : 5 ≤ w3.val := by
      fin_cases w3
      · exact absurd rfl hw3_ne0
      · exact absurd h3w3 hno31
      · exact absurd h3w3 hno32
      · exact absurd h3w3 (G'.loopless.irrefl 3)
      · exact absurd rfl hw3_ne4
      · decide
      · decide
      · decide
      · decide
      · decide
    let v3 : Fin 5 := ⟨w3.val - 5, by omega⟩
    have hv3_eq : v3.val + 5 = w3.val := by dsimp only [v3]; omega
    have hG3 : ∀ v : Fin 10, G'.Adj 3 v ↔ v = 0 ∨ v = 4 ∨ v = w3 := by
      intro v
      by_cases hv0 : v = 0
      · subst hv0; simp [h3_0]
      · by_cases hv4 : v = 4
        · subst hv4; simp [h3_4]
        · have hiff : G'.Adj 3 v ↔ v ∈ ((G'.neighborFinset 3).erase 0).erase 4 := by
            simp [Finset.mem_erase, SimpleGraph.mem_neighborFinset, hv0, hv4]
          rw [hiff, hw3_eq]
          simp [hv0, hv4]
    let adj := mkAdj10 c2.val 3 (v3.val + 5) (v3.val + 5) b56 b57 b58 b59 b67 b68 b69 b78 b79 b89
    have hadj_lt : ∀ u v : Fin 10, u.val < v.val → (G'.Adj u v ↔ adj u v = true) := by
      intro u v huv
      fin_cases u <;> fin_cases v <;> dsimp only at huv
      all_goals first
        | omega
        | simp [adj, mkAdj10, hG0, hG1, hG2, hG3, hG4, hv3_eq,
            b56, b57, b58, b59, b67, b68, b69, b78, b79, b89, Fin.ext_iff]
    have hadj : ∀ u v : Fin 10, G'.Adj u v ↔ adj u v = true := by
      intro u v
      rcases lt_trichotomy u.val v.val with hlt | heq | hgt
      · exact hadj_lt u v hlt
      · have huv : u = v := Fin.ext heq
        subst huv
        have hf : adj u u = false := mkAdj10_diag c2.val 3 (v3.val + 5) (v3.val + 5)
          (by rcases hc2 with rfl | rfl <;> omega) (Or.inl rfl) (by omega) (by omega)
          b56 b57 b58 b59 b67 b68 b69 b78 b79 b89 u
        simp [hf]
      · dsimp only [adj]
        rw [adj_comm_iff G', mkAdj10_sym]
        exact hadj_lt v u hgt
    have hdeqs := degCount10_eq c2.val 3 (v3.val + 5) (v3.val + 5) b56 b57 b58 b59 b67 b68 b69 b78 b79 b89
    have h5 := hdeqs.1.symm.trans ((degCount_eq_degree G' adj hadj 5).trans (hdeg' 5))
    have h6 := hdeqs.2.1.symm.trans ((degCount_eq_degree G' adj hadj 6).trans (hdeg' 6))
    have h7 := hdeqs.2.2.1.symm.trans ((degCount_eq_degree G' adj hadj 7).trans (hdeg' 7))
    have h8 := hdeqs.2.2.2.1.symm.trans ((degCount_eq_degree G' adj hadj 8).trans (hdeg' 8))
    have h9 := hdeqs.2.2.2.2.symm.trans ((degCount_eq_degree G' adj hadj 9).trans (hdeg' 9))
    have htri_b : triFreeFin 10 adj = true := triFreeFin_of_cliqueFree G' htri' adj hadj
    rcases hc2 with rfl | rfl
    · exact (check10NoSol_sound (allFin_sound checkB1aFast_eq v3)
        b56 b57 b58 b59 b67 b68 b69 b78 b79 b89 h5 h6 h7 h8 h9 htri_b).elim
    · have hchk := check10Body_sound (allFin_sound checkB2aFast_eq v3)
        b56 b57 b58 b59 b67 b68 b69 b78 b79 b89 h5 h6 h7 h8 h9 htri_b
      exact tait_of_taitOkFin G' adj hadj _ (color10B2a_sym _ _) hchk
  · -- n4 != 3: vertex 3 has neighbor 0 and 2 neighbors in {5,6,7,8,9}
    have hno34 : ¬ G'.Adj 3 4 := by
      intro h
      have h4 := (hG4 3).mp h.symm
      rcases h4 with h1 | h2 | h3
      · exact absurd h1 (by decide)
      · exact absurd h2 (by decide)
      · exact hn43 h3.symm
    have hcard3 : ((G'.neighborFinset 3).erase 0).card = 2 := by
      rw [Finset.card_erase_of_mem ((G'.mem_neighborFinset 3 0).mpr h3_0),
        G'.card_neighborFinset_eq_degree, hdeg' 3]
    obtain ⟨u3, v3, huv3, hN3⟩ := card_eq_two_ex hcard3
    have hge5 : ∀ x ∈ (G'.neighborFinset 3).erase 0, 5 ≤ x.val := by
      intro x hx
      obtain ⟨hx0, hxadj⟩ := Finset.mem_erase.mp hx
      have h3x : G'.Adj 3 x := (G'.mem_neighborFinset 3 x).mp hxadj
      fin_cases x
      · exact absurd rfl hx0
      · exact absurd h3x hno31
      · exact absurd h3x hno32
      · exact absurd h3x (G'.loopless.irrefl 3)
      · exact absurd h3x hno34
      · decide
      · decide
      · decide
      · decide
      · decide
    have hu5 : 5 ≤ u3.val := hge5 u3 (by rw [hN3]; simp)
    have hv5 : 5 ≤ v3.val := hge5 v3 (by rw [hN3]; simp)
    obtain ⟨idx3, hidx3⟩ := exists_pair5_fin u3 v3 hu5 hv5 huv3
    have hG3 : ∀ v : Fin 10, G'.Adj 3 v ↔ v = 0 ∨ v = (pair5 idx3).1 ∨ v = (pair5 idx3).2 := by
      intro v
      by_cases hv0 : v = 0
      · subst hv0; simp [h3_0]
      · have hiff : G'.Adj 3 v ↔ v ∈ (G'.neighborFinset 3).erase 0 := by
          simp [Finset.mem_erase, SimpleGraph.mem_neighborFinset, hv0]
        rw [hiff, hN3]
        simp only [Finset.mem_insert, Finset.mem_singleton, hv0, false_or]
        exact hidx3 v
    have hc2n4 : (c2 = 5 ∧ n4 = 6) ∨ (c2 = 6 ∧ n4 = 7) := by
      rcases hn4 with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
      · exact absurd h2 hn43
      · exact Or.inl ⟨h1, h2⟩
      · exact absurd h2 hn43
      · exact Or.inr ⟨h1, h2⟩
    let adj := mkAdj10 c2.val n4.val (pair5 idx3).1.val (pair5 idx3).2.val
      b56 b57 b58 b59 b67 b68 b69 b78 b79 b89
    have hadj_lt : ∀ u v : Fin 10, u.val < v.val → (G'.Adj u v ↔ adj u v = true) := by
      intro u v huv
      have hn4_ne3 : n4.val ≠ 3 := fun h => hn43 (Fin.ext h)
      fin_cases u <;> fin_cases v <;> dsimp only at huv
      all_goals first
        | omega
        | simp [adj, mkAdj10, hG0, hG1, hG2, hG3, hG4, hn4_ne3,
            b56, b57, b58, b59, b67, b68, b69, b78, b79, b89, Fin.ext_iff]
    have hadj : ∀ u v : Fin 10, G'.Adj u v ↔ adj u v = true := by
      intro u v
      rcases lt_trichotomy u.val v.val with hlt | heq | hgt
      · exact hadj_lt u v hlt
      · have huv : u = v := Fin.ext heq
        subst huv
        have hp5 := pair5_ge5 idx3
        have hf : adj u u = false := mkAdj10_diag c2.val n4.val (pair5 idx3).1.val (pair5 idx3).2.val
          (by rcases hc2n4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
          (Or.inr (by rcases hc2n4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega))
          hp5.1 hp5.2 b56 b57 b58 b59 b67 b68 b69 b78 b79 b89 u
        simp [hf]
      · dsimp only [adj]
        rw [adj_comm_iff G', mkAdj10_sym]
        exact hadj_lt v u hgt
    have hdeqs := degCount10_eq c2.val n4.val (pair5 idx3).1.val (pair5 idx3).2.val
      b56 b57 b58 b59 b67 b68 b69 b78 b79 b89
    have h5 := hdeqs.1.symm.trans ((degCount_eq_degree G' adj hadj 5).trans (hdeg' 5))
    have h6 := hdeqs.2.1.symm.trans ((degCount_eq_degree G' adj hadj 6).trans (hdeg' 6))
    have h7 := hdeqs.2.2.1.symm.trans ((degCount_eq_degree G' adj hadj 7).trans (hdeg' 7))
    have h8 := hdeqs.2.2.2.1.symm.trans ((degCount_eq_degree G' adj hadj 8).trans (hdeg' 8))
    have h9 := hdeqs.2.2.2.2.symm.trans ((degCount_eq_degree G' adj hadj 9).trans (hdeg' 9))
    have htri_b : triFreeFin 10 adj = true := triFreeFin_of_cliqueFree G' htri' adj hadj
    rcases hc2n4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hchk := check10Body_sound (allFin_sound checkB1bFast_eq idx3)
        b56 b57 b58 b59 b67 b68 b69 b78 b79 b89 h5 h6 h7 h8 h9 htri_b
      exact tait_of_taitOkFin G' adj hadj _ (color10B1b_sym _ _) hchk
    · have hchk := check10Body_sound (allFin_sound checkB2bFast_eq idx3)
        b56 b57 b58 b59 b67 b68 b69 b78 b79 b89 h5 h6 h7 h8 h9 htri_b
      exact tait_of_taitOkFin G' adj hadj _ (color10B2b_sym _ _) hchk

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

private lemma case_n10_hasC4 (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (htri : G.CliqueFree 3)
    (a b c d : Fin 10) (hac : a ≠ c) (hbd : b ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a) :
    ∃ col : Sym2 (Fin 10) → Fin 3, ∀ v, Set.InjOn col ↑(G.incidenceFinset v) := by
  have hab_ne : a ≠ b := hab.ne
  have had_ne : a ≠ d := hda.ne.symm
  have hbc_ne : b ≠ c := hbc.ne
  have hcd_ne : c ≠ d := hcd.ne
  obtain ⟨v3, hv3b, hv3d, hav3, hNa⟩ := third_neighbor G hdeg hbd hab hda.symm
  obtain ⟨x5, hx5a, hx5c, hbx5, hNb⟩ := third_neighbor G hdeg hac hab.symm hbc
  obtain ⟨y, hya, hyc, hdy, hNd⟩ := third_neighbor G hdeg hac hda hcd.symm
  obtain ⟨z, hzb, hzd, hcz, hNc⟩ := third_neighbor G hdeg hbd hbc.symm hcd
  have hv3a : v3 ≠ a := hav3.ne.symm
  have hv3c : v3 ≠ c := fun h => by subst h; exact not_triangle htri hab hav3 hbc
  have hx5b : x5 ≠ b := hbx5.ne.symm
  have hx5d : x5 ≠ d := fun h => by subst h; exact not_triangle htri hab hda.symm hbx5
  have hx5v3 : x5 ≠ v3 := fun h => by subst h; exact not_triangle htri hab hav3 hbx5
  have hyd : y ≠ d := hdy.ne.symm
  have hyb : y ≠ b := fun h => by subst h; exact not_triangle htri hda.symm hab hdy
  have hyv3 : y ≠ v3 := fun h => by subst h; exact not_triangle htri hda.symm hav3 hdy
  have hzc : z ≠ c := hcz.ne.symm
  have hza : z ≠ a := fun h => by subst h; exact not_triangle htri hbc.symm hcz hab.symm
  have hzx5 : z ≠ x5 := fun h => by subst h; exact not_triangle htri hbc hbx5 hcz
  have hzy : z ≠ y := fun h => by subst h; exact not_triangle htri hcd hcz hdy
  have mk_comap_nb : ∀ (e : Fin 10 ≃ Fin 10) (u p q r : Fin 10)
      (hN : ∀ v, G.Adj (e u) v ↔ v = e p ∨ v = e q ∨ v = e r),
      ∀ v, (G.comap e).Adj u v ↔ v = p ∨ v = q ∨ v = r := by
    intro e u p q r hN v
    change G.Adj (e u) (e v) ↔ _
    rw [hN (e v)]
    constructor
    · rintro (h | h | h)
      · exact Or.inl (e.injective h)
      · exact Or.inr (Or.inl (e.injective h))
      · exact Or.inr (Or.inr (e.injective h))
    · rintro (rfl | rfl | rfl) <;> simp
  let l6 : List (Fin 10) := [a, b, d, v3, c, x5]
  have hpw6 : AllDiff l6 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ⟨(fun _ h => by cases h), trivial⟩⟩
    · intro w hw; simp at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact hab_ne
      · exact had_ne
      · exact hv3a.symm
      · exact hac
      · exact hx5a.symm
    · intro w hw; simp at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact hbd
      · exact hv3b.symm
      · exact hbc_ne
      · exact hx5b.symm
    · intro w hw; simp at hw
      rcases hw with rfl | rfl | rfl
      · exact hv3d.symm
      · exact hcd_ne.symm
      · exact hx5d.symm
    · intro w hw; simp at hw
      rcases hw with rfl | rfl
      · exact hv3c
      · exact hx5v3.symm
    · intro w hw; simp at hw
      rcases hw with rfl
      exact hx5c.symm
  by_cases hyx : y = x5
  · subst y
    by_cases hzv3 : z = v3
    · subst z
      let f6 : Fin 6 → Fin 10 := fun i => listGet 0 l6 i.val
      have hf6 : Function.Injective f6 := fin_list_inj 0 l6 rfl hpw6
      obtain ⟨e, he⟩ := exists_perm_of_inj (by decide : 6 ≤ 10) f6 hf6
      have he0 : e 0 = a := he 0; have he1 : e 1 = b := he 1
      have he2 : e 2 = d := he 2; have he3 : e 3 = v3 := he 3
      have he4 : e 4 = c := he 4; have he5 : e 5 = x5 := he 5
      exact tait_of_comap G e (branchB_finish (G.comap e)
        (fun v => (comap_degree G e v).trans (hdeg (e v)))
        (comap_cliqueFree G e htri) 5 3 (Or.inl rfl) (Or.inl ⟨rfl, Or.inl rfl⟩)
        (mk_comap_nb e 0 1 2 3 (by rw [he0, he1, he2, he3]; exact hNa))
        (mk_comap_nb e 1 0 4 5 (by rw [he1, he0, he4, he5]; exact hNb))
        (mk_comap_nb e 2 0 4 5 (by rw [he2, he0, he4, he5]; exact hNd))
        (mk_comap_nb e 4 1 2 3 (by rw [he4, he1, he2, he3]; exact hNc)))
    · have hpw7 : AllDiff (l6 ++ [z]) := allDiff_append_singleton hpw6 fun w hw => by
        simp [l6] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hza.symm
        · exact hzb.symm
        · exact hzd.symm
        · exact Ne.symm hzv3
        · exact hzc.symm
        · exact hzx5.symm
      let f7 : Fin 7 → Fin 10 := fun i => listGet 0 (l6 ++ [z]) i.val
      have hf7 : Function.Injective f7 := fin_list_inj 0 (l6 ++ [z]) rfl hpw7
      obtain ⟨e, he⟩ := exists_perm_of_inj (by decide : 7 ≤ 10) f7 hf7
      have he0 : e 0 = a := he 0; have he1 : e 1 = b := he 1
      have he2 : e 2 = d := he 2; have he3 : e 3 = v3 := he 3
      have he4 : e 4 = c := he 4; have he5 : e 5 = x5 := he 5
      have he6 : e 6 = z := he 6
      exact tait_of_comap G e (branchB_finish (G.comap e)
        (fun v => (comap_degree G e v).trans (hdeg (e v)))
        (comap_cliqueFree G e htri) 5 6 (Or.inl rfl) (Or.inl ⟨rfl, Or.inr rfl⟩)
        (mk_comap_nb e 0 1 2 3 (by rw [he0, he1, he2, he3]; exact hNa))
        (mk_comap_nb e 1 0 4 5 (by rw [he1, he0, he4, he5]; exact hNb))
        (mk_comap_nb e 2 0 4 5 (by rw [he2, he0, he4, he5]; exact hNd))
        (mk_comap_nb e 4 1 2 6 (by rw [he4, he1, he2, he6]; exact hNc)))
  · have hpw7y : AllDiff (l6 ++ [y]) := allDiff_append_singleton hpw6 fun w hw => by
      simp [l6] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hya.symm
      · exact hyb.symm
      · exact hyd.symm
      · exact hyv3.symm
      · exact hyc.symm
      · exact Ne.symm hyx
    by_cases hzv3 : z = v3
    · subst z
      let f7 : Fin 7 → Fin 10 := fun i => listGet 0 (l6 ++ [y]) i.val
      have hf7 : Function.Injective f7 := fin_list_inj 0 (l6 ++ [y]) rfl hpw7y
      obtain ⟨e, he⟩ := exists_perm_of_inj (by decide : 7 ≤ 10) f7 hf7
      have he0 : e 0 = a := he 0; have he1 : e 1 = b := he 1
      have he2 : e 2 = d := he 2; have he3 : e 3 = v3 := he 3
      have he4 : e 4 = c := he 4; have he5 : e 5 = x5 := he 5
      have he6 : e 6 = y := he 6
      exact tait_of_comap G e (branchB_finish (G.comap e)
        (fun v => (comap_degree G e v).trans (hdeg (e v)))
        (comap_cliqueFree G e htri) 6 3 (Or.inr rfl) (Or.inr ⟨rfl, Or.inl rfl⟩)
        (mk_comap_nb e 0 1 2 3 (by rw [he0, he1, he2, he3]; exact hNa))
        (mk_comap_nb e 1 0 4 5 (by rw [he1, he0, he4, he5]; exact hNb))
        (mk_comap_nb e 2 0 4 6 (by rw [he2, he0, he4, he6]; exact hNd))
        (mk_comap_nb e 4 1 2 3 (by rw [he4, he1, he2, he3]; exact hNc)))
    · have hpw8 : AllDiff ((l6 ++ [y]) ++ [z]) := allDiff_append_singleton hpw7y fun w hw => by
        rcases List.mem_append.mp hw with hw6 | hwy
        · simp [l6] at hw6
          rcases hw6 with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hza.symm
          · exact hzb.symm
          · exact hzd.symm
          · exact Ne.symm hzv3
          · exact hzc.symm
          · exact hzx5.symm
        · simp at hwy
          rcases hwy with rfl
          exact hzy.symm
      let f8 : Fin 8 → Fin 10 := fun i => listGet 0 ((l6 ++ [y]) ++ [z]) i.val
      have hf8 : Function.Injective f8 := fin_list_inj 0 ((l6 ++ [y]) ++ [z]) rfl hpw8
      obtain ⟨e, he⟩ := exists_perm_of_inj (by decide : 8 ≤ 10) f8 hf8
      have he0 : e 0 = a := he 0; have he1 : e 1 = b := he 1
      have he2 : e 2 = d := he 2; have he3 : e 3 = v3 := he 3
      have he4 : e 4 = c := he 4; have he5 : e 5 = x5 := he 5
      have he6 : e 6 = y := he 6; have he7 : e 7 = z := he 7
      exact tait_of_comap G e (branchB_finish (G.comap e)
        (fun v => (comap_degree G e v).trans (hdeg (e v)))
        (comap_cliqueFree G e htri) 6 7 (Or.inr rfl) (Or.inr ⟨rfl, Or.inr rfl⟩)
        (mk_comap_nb e 0 1 2 3 (by rw [he0, he1, he2, he3]; exact hNa))
        (mk_comap_nb e 1 0 4 5 (by rw [he1, he0, he4, he5]; exact hNb))
        (mk_comap_nb e 2 0 4 6 (by rw [he2, he0, he4, he6]; exact hNd))
        (mk_comap_nb e 4 1 2 7 (by rw [he4, he1, he2, he7]; exact hNc)))

private lemma case_n10 (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (htri : G.CliqueFree 3) :
    (∃ c : Sym2 (Fin 10) → Fin 3, ∀ v, Set.InjOn c ↑(G.incidenceFinset v)) ∨
    (∃ f : Fin 10 ↪ Fin 10, G.edgeFinset = petersenFinset.map f.sym2Map) := by
  by_cases hC4 : ∃ a b c d : Fin 10, a ≠ c ∧ b ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
  · obtain ⟨a, b, c, d, hac, hbd, hab, hbc, hcd, hda⟩ := hC4
    exact Or.inl (case_n10_hasC4 G hdeg htri a b c d hac hbd hab hbc hcd hda)
  · push Not at hC4
    exact Or.inr (case_n10_noC4 G hdeg htri hC4)

end AlonTarsiSmallCubic

theorem OMA.solution :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro n h6 h10 hEven G _ _hconn hdeg htri
  obtain ⟨k, hk⟩ := hEven
  have hn : n = 6 ∨ n = 8 ∨ n = 10 := by omega
  rcases hn with rfl | rfl | rfl
  · exact Or.inl (AlonTarsiSmallCubic.case_n6 G hdeg htri)
  · exact Or.inl (AlonTarsiSmallCubic.case_n8 G hdeg htri)
  · exact AlonTarsiSmallCubic.case_n10 G hdeg htri
