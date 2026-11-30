import FormalConjectures.ErdosProblems.«554»

open SimpleGraph Finset
namespace E554U

private lemma gpath {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) (L : ℕ) (hdeg : ∀ w ∈ W, L ≤ (W.filter (G.Adj w)).card) (w₀ : V) (hw₀ : w₀ ∈ W) :
    ∀ m ≤ L, ∃ u w : V, ∃ p : G.Walk u w, p.IsPath ∧ p.length = m ∧ ∀ x ∈ p.support, x ∈ W
  | 0, _ => ⟨w₀, w₀, .nil, .nil, rfl, by simp [hw₀]⟩
  | m + 1, hm => by
    obtain ⟨u, w, p, hp, hlen, hsup⟩ := gpath G W L hdeg w₀ hw₀ m (by omega)
    have ⟨x, hx, hxp⟩ : ∃ x ∈ W.filter (G.Adj u), x ∉ p.support := by
      by_contra hcon; push Not at hcon
      have hsub : W.filter (G.Adj u) ⊆ p.support.toFinset.erase u := fun x hx =>
        mem_erase.mpr ⟨fun e => G.irrefl (e ▸ (mem_filter.mp hx).2), List.mem_toFinset.mpr (hcon x hx)⟩
      have h1 := card_le_card hsub
      have h2 := List.toFinset_card_le p.support; rw [Walk.length_support] at h2
      rw [card_erase_of_mem (by simp)] at h1; have := hdeg u (hsup u p.start_mem_support); omega
    have hadj : G.Adj x u := (mem_filter.mp hx).2.symm
    exact ⟨x, w, .cons hadj p, (Walk.cons_isPath_iff hadj p).mpr ⟨hp, hxp⟩, by simp [hlen],
      fun y hy => by rcases List.mem_cons.mp hy with rfl | hy; exact (mem_filter.mp hx).1; exact hsup y hy⟩

private def dg {W : Type*} [DecidableEq W] (P : W → W → Prop) [DecidableRel P] (X : Finset W) (x : W) := (X.filter (P x)).card
private def oc {W : Type*} [DecidableEq W] (P : W → W → Prop) [DecidableRel P] (X : Finset W) := ∑ x ∈ X, dg P X x

private lemma oc_or {W : Type*} [DecidableEq W] (P Q R : W → W → Prop) [DecidableRel P] [DecidableRel Q] [DecidableRel R]
    (h : ∀ x y, R x y → P x y ∨ Q x y) (X : Finset W) : oc R X ≤ oc P X + oc Q X := by
  unfold oc; rw [← sum_add_distrib]; refine sum_le_sum fun x _ => (card_le_card fun y hy => ?_).trans (card_union_le _ _)
  rw [mem_filter] at hy; rw [mem_union, mem_filter, mem_filter]
  exact (h x y hy.2).imp (⟨hy.1, ·⟩) (⟨hy.1, ·⟩)

private lemma sparse {W : Type*} [DecidableEq W] (P : W → W → Prop) [DecidableRel P] (hs : ∀ x y, P x y → P y x)
    (S : Finset W) (q : ℕ) (hlow : ∀ X ⊆ S, X.Nonempty → ∃ x ∈ X, dg P X x ≤ q) :
    ∀ X ⊆ S, oc P X ≤ 2 * q * X.card := fun X => by
  induction X using Finset.strongInduction with
  | H X ih =>
    intro hXS; rcases X.eq_empty_or_nonempty with rfl | hne; · simp [oc]
    obtain ⟨x, hx, hdx⟩ := hlow X hXS hne
    have h1 : oc P X ≤ oc P (X.erase x) + 2 * dg P X x := by
      unfold oc; rw [← add_sum_erase X _ hx]
      have ha (y) (_ : y ∈ X.erase x) : dg P X y ≤ dg P (X.erase x) y + if P y x then 1 else 0 := by
        calc (X.filter (P y)).card ≤ ((X.erase x).filter (P y) ∪ ({x} : Finset W).filter (P y)).card :=
              card_le_card fun z hz => by
                rw [mem_filter] at hz; rw [mem_union, mem_filter, mem_filter, mem_erase, mem_singleton]
                by_cases hzx : z = x; exact .inr ⟨hzx, hz.2⟩; exact .inl ⟨⟨hzx, hz.1⟩, hz.2⟩
          _ ≤ _ := card_union_le _ _
          _ = _ := by rw [filter_singleton]; split_ifs <;> simp [dg]
      have hb : ∑ y ∈ X.erase x, (if P y x then 1 else 0) ≤ dg P X x := by
        rw [← card_filter]; exact card_le_card fun y hy => by
          rw [mem_filter, mem_erase] at hy; exact mem_filter.mpr ⟨hy.1.2, hs _ _ hy.2⟩
      have hc := sum_le_sum ha; rw [sum_add_distrib] at hc; omega
    have h2 := ih (X.erase x) (erase_ssubset hx) ((erase_subset _ _).trans hXS)
    have h3 := card_erase_add_one hx; nlinarith

private def bnd (q : ℕ) : ℕ → ℕ → ℕ
  | s, 0 => 2 * s + 1
  | s, k + 1 => 1 + 2 * s + (k + 1) * bnd q (s + q) k

private lemma bnd_le (q : ℕ) : ∀ k s, bnd q s k + (2 * (s + k * q) + 1) ≤ 3 * (2 * (s + k * q) + 1) * k.factorial
  | 0, s => by simp [bnd]; omega
  | k + 1, s => by
    have h := bnd_le q k (s + q)
    rw [show s + q + k * q = s + (k + 1) * q by ring] at h
    set C := 2 * (s + (k + 1) * q) + 1 with hC
    have hs : 1 + 2 * s ≤ C := by rw [hC]; nlinarith
    simp only [bnd]; rw [Nat.factorial_succ]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [bnd, Nat.factorial_zero] at h ⊢; nlinarith
    · nlinarith [Nat.factorial_pos k]

private lemma main_cnt {V : Type*} [Fintype V] [DecidableEq V] (n : ℕ) (hn : 1 ≤ n) {K : ℕ}
    (C : TopEdgeLabeling V (Fin K)) (hfree : ∀ c, ¬cycleGraph (2 * n + 1) ⊑ C.labelGraph c) :
    ∀ k (A : Finset (Fin K)), A.card = k → ∀ s (U : Finset V),
      (∀ X ⊆ U, oc (fun x y => x ≠ y ∧ ∀ c ∈ A, ¬(C.labelGraph c).Adj x y) X ≤ 2 * s * X.card) →
      U.card ≤ bnd (2 * n - 2) s k
  | 0, A, hA, s, U, hU => by
    rw [card_eq_zero] at hA; subst hA
    have h := hU U le_rfl
    have e : oc (fun x y => x ≠ y ∧ ∀ c ∈ (∅ : Finset (Fin K)), ¬(C.labelGraph c).Adj x y) U = U.card * (U.card - 1) := by
      unfold oc dg; simp only [notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
      rw [sum_congr rfl fun x hx => by rw [filter_ne, card_erase_of_mem hx]]; simp
    rw [e] at h; simp only [bnd]
    rcases Nat.eq_zero_or_pos U.card with h0 | h0
    · omega
    · have : U.card - 1 ≤ 2 * s := by by_contra hc; push Not at hc; nlinarith
      omega
  | k + 1, A, hA, s, U, hU => by
    rcases U.eq_empty_or_nonempty with rfl | hne; · simp
    obtain ⟨v, _, hv⟩ : ∃ x ∈ U, dg (fun x y => x ≠ y ∧ ∀ c ∈ A, ¬(C.labelGraph c).Adj x y) U x ≤ 2 * s :=
      exists_le_of_sum_le hne (by rw [sum_const, smul_eq_mul]; have := hU U le_rfl; unfold oc at this; linarith)
    have hS (c) (hc : c ∈ A) : (U.filter ((C.labelGraph c).Adj v)).card ≤ bnd (2 * n - 2) (s + (2 * n - 2)) k := by
      set S := U.filter ((C.labelGraph c).Adj v)
      have hlow (X) (hXS : X ⊆ S) (hXne : X.Nonempty) : ∃ x ∈ X, dg (C.labelGraph c).Adj X x ≤ 2 * n - 2 := by
        by_contra hcon; push Not at hcon; obtain ⟨w₀, hw₀⟩ := hXne
        obtain ⟨u, w, p, hp, hlen, hsup⟩ := gpath (C.labelGraph c) X (2 * n - 1)
          (fun w hw => by have := hcon w hw; unfold dg at this; omega) w₀ hw₀ (2 * n - 1) le_rfl
        have hvS (y) (hy : y ∈ X) : (C.labelGraph c).Adj v y := (mem_filter.mp (hXS hy)).2
        have hv' : v ∉ p.support := fun hvp => (C.labelGraph c).irrefl (hvS v (hsup v hvp))
        refine hfree c ((cycleGraph_isContained_iff (by omega)).mpr ⟨v, .cons (hvS u (hsup u p.start_mem_support)) (p.concat (hvS w (hsup w p.end_mem_support)).symm), ?_, by simp [Walk.length_concat, hlen]; omega⟩)
        rw [Walk.cons_isCycle_iff]; refine ⟨hp.concat hv' _, fun hmem => ?_⟩
        rw [Walk.edges_concat] at hmem; simp only [List.concat_eq_append, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with h | h
        · exact hv' (p.fst_mem_support_of_mem_edges h)
        · rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hv' (h1 ▸ p.end_mem_support)
          · subst h2; have := Walk.nil_iff_length_eq.mp (Walk.isPath_iff_nil.mp hp); omega
      have hsp := sparse (C.labelGraph c).Adj (fun _ _ h => h.symm) S (2 * n - 2) hlow
      refine main_cnt n hn C hfree k (A.erase c) (by rw [card_erase_of_mem hc, hA]; rfl) (s + (2 * n - 2)) S fun X hXS => ?_
      have h1 := oc_or (fun x y => x ≠ y ∧ ∀ c ∈ A, ¬(C.labelGraph c).Adj x y) (C.labelGraph c).Adj
        (fun x y => x ≠ y ∧ ∀ c' ∈ A.erase c, ¬(C.labelGraph c').Adj x y)
        (fun x y ⟨hxy, hno⟩ => by by_cases hc' : (C.labelGraph c).Adj x y; exact .inr hc'; exact .inl ⟨hxy, fun c' hc'A => by by_cases e : c' = c; subst e; exact hc'; exact hno c' (mem_erase.mpr ⟨e, hc'A⟩)⟩) X
      have h2 := hU X (hXS.trans (filter_subset _ _)); have h3 := hsp X hXS; nlinarith
    have hcov : U ⊆ insert v (U.filter (fun u => v ≠ u ∧ ∀ c ∈ A, ¬(C.labelGraph c).Adj v u) ∪ A.biUnion fun c => U.filter ((C.labelGraph c).Adj v)) := fun u hu => by
      rw [mem_insert, mem_union, mem_filter, mem_biUnion]
      by_cases huv : u = v; exact .inl huv
      by_cases hall : ∀ c ∈ A, ¬(C.labelGraph c).Adj v u; exact .inr (.inl ⟨hu, Ne.symm huv, hall⟩)
      push Not at hall; obtain ⟨c, hcA, ha⟩ := hall; exact .inr (.inr ⟨c, hcA, mem_filter.mpr ⟨hu, ha⟩⟩)
    have hc1 := (card_le_card hcov).trans (card_insert_le _ _)
    have hc3 := card_union_le (U.filter (fun u => v ≠ u ∧ ∀ c ∈ A, ¬(C.labelGraph c).Adj v u)) (A.biUnion fun c => U.filter ((C.labelGraph c).Adj v))
    have hc4 := card_biUnion_le.trans ((sum_le_sum hS).trans (by rw [sum_const, smul_eq_mul, hA]))
    have hv' : (U.filter (fun u => v ≠ u ∧ ∀ c ∈ A, ¬(C.labelGraph c).Adj v u)).card ≤ 2 * s := hv
    simp only [bnd]; omega

end E554U

open SimpleGraph Finset E554U in
theorem OMA.solution : type_of% @Erdos554.erdos_554.variants.upper_bound := fun n hn k hk => Nat.sInf_le fun C => by
  by_contra hcon; push Not at hcon
  have h := main_cnt n hn C (fun c ⟨f⟩ => (hcon c).false f) k univ (by simp) 0 univ fun X _ => by
    have : oc (fun x y => x ≠ y ∧ ∀ c ∈ (univ : Finset (Fin k)), ¬(C.labelGraph c).Adj x y) X = 0 :=
      sum_eq_zero fun x _ => card_eq_zero.mpr <| filter_eq_empty_iff.mpr fun y _ ⟨hxy, hno⟩ =>
        hno (C.get x y hxy) (mem_univ _) ((TopEdgeLabeling.labelGraph_adj x y).mpr ⟨hxy, rfl⟩)
    rw [this]; exact Nat.zero_le _
  rw [card_univ, Fintype.card_fin] at h
  have hb := bnd_le (2 * n - 2) k 0; simp only [zero_add] at hb
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e2 : 2 * (m + 1) - 2 = 2 * m := by omega
  rw [e2] at hb h
  have e1 : (j + 1 + 2).factorial = (j + 3) * (j + 2) * (j + 1).factorial := by rw [Nat.factorial_succ, Nat.factorial_succ]; ring
  have key : 3 * (2 * ((j + 1) * (2 * m)) + 1) ≤ 2 * (m + 1) * ((j + 3) * (j + 2)) := by
    nlinarith [Nat.mul_le_mul_left m (Nat.le_mul_self j)]
  have h4 := Nat.mul_le_mul_right (j + 1).factorial key
  rw [e1] at h; nlinarith [Nat.factorial_pos (j + 1)]
