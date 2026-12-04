import OMAStatements.S_mo_358849
import Mathlib

-- Problem: Minimum number of swaps needed to 'group' a sequence?
-- Upstream: formal-conjectures statements/mo-358849.lean:0 (declaration OMA.S_mo_358849.main)
-- Credit: @Value-DD (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_358849



/-- product of the swaps in a list, left to right -/
def listPerm {I : Type*} [DecidableEq I] (p : List (I × I)) : Equiv.Perm I :=
  (p.map fun ab => Equiv.swap ab.1 ab.2).prod

/-- PROVED: executing a swap list is precomposition with the product permutation. -/
theorem exec_eq {I C : Type*} [DecidableEq I] (s : I → C) (p : List (I × I)) :
    Exec s p = s ∘ ⇑(listPerm p) := by
  induction p generalizing s with
  | nil => rfl
  | cons ab xs ih =>
    obtain ⟨a, b⟩ := ab
    simp only [Exec, ih, listPerm, List.map_cons, List.prod_cons, Equiv.Perm.coe_mul]
    rfl

/-- GAP 1a: search is the bounded-budget reachability test. -/
theorem search_iff {n m : ℕ} (w : Fin n → Fin m) (k : ℕ) :
    search w k = true ↔ ∃ p : List (Fin n × Fin n), p.length ≤ k ∧ Grouped (Exec w p) := by
  induction k generalizing w with
  | zero =>
    simp only [search, decide_eq_true_iff]
    constructor
    · intro h; exact ⟨[], le_refl _, h⟩
    · rintro ⟨p, hp, h⟩
      have : p = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; exact h
  | succ k ih =>
    simp only [search, decide_eq_true_iff, ih]
    constructor
    · rintro (h | ⟨a, b, p, hp, h⟩)
      · exact ⟨[], Nat.zero_le _, h⟩
      · exact ⟨(a,b) :: p, by simp; omega, h⟩
    · rintro ⟨p, hp, h⟩
      cases p with
      | nil => exact Or.inl h
      | cons ab xs =>
        obtain ⟨a, b⟩ := ab
        exact Or.inr ⟨a, b, xs, by simp at hp; omega, h⟩

/-- GAP 1b: every permutation is a product of at most card(support) swaps
  (induction on support size via Equiv.Perm.card_support_swap_mul). -/
theorem swap_list_of_perm {I : Type*} [DecidableEq I] [Fintype I] (f : Equiv.Perm I) :
    ∃ p : List (I × I), p.length ≤ f.support.card ∧ listPerm p = f := by
  induction h : f.support.card using Nat.strong_induction_on generalizing f with
  | _ N ih =>
    by_cases hf : f = 1
    · subst hf; exact ⟨[], by simp, rfl⟩
    · obtain ⟨x, hx⟩ : ∃ x, f x ≠ x := by
        by_contra hc
        push Not at hc
        exact hf (Equiv.ext hc)
      have hlt := Equiv.Perm.card_support_swap_mul hx
      obtain ⟨q, hq, hq'⟩ := ih _ (h ▸ hlt) (Equiv.swap x (f x) * f) rfl
      refine ⟨(x, f x) :: q, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · simp only [listPerm, List.map_cons, List.prod_cons]
        change Equiv.swap x (f x) * listPerm q = f
        rw [hq', ← mul_assoc, Equiv.swap_mul_self, one_mul]

/-- GAP 1c: n swaps always suffice (sort the word with Tuple.sort, then GAP 1b). -/
theorem group_within_n {n m : ℕ} (w : Fin n → Fin m) :
    ∃ p : List (Fin n × Fin n), p.length ≤ n ∧ Grouped (Exec w p) := by
  obtain ⟨q, hq, hq'⟩ := swap_list_of_perm (Tuple.sort w)
  refine ⟨q, le_trans hq ?_, ?_⟩
  · simpa using Finset.card_le_univ (Tuple.sort w).support
  · rw [exec_eq, hq']
    have hm := Tuple.monotone_sort w
    intro i j l hij hjl he
    exact le_antisymm (he ▸ hm hjl) (hm hij)

/-- PROVED: first conjunct. -/
theorem conj1 {n m : ℕ} (w : Fin n → Fin m) :
    IsLeast {k : ℕ | ∃ p : List (Fin n × Fin n), p.length ≤ k ∧ Grouped (Exec w p)} (minimum w) := by
  constructor
  · unfold minimum
    dsimp only
    set S := insert n ((Finset.range n).filter fun k => search w k = true) with hS
    have hmem := Finset.min'_mem S (Finset.insert_nonempty _ _)
    rcases Finset.mem_insert.1 hmem with h | h
    · simp only [Set.mem_ofPred_eq]; rw [h]; exact group_within_n w
    · simp only [Set.mem_ofPred_eq]; exact (search_iff w _).1 (Finset.mem_filter.1 h).2
  · rintro k ⟨p, hp, hg⟩
    unfold minimum
    by_cases hk : n ≤ k
    · exact le_trans (Finset.min'_le _ _ (Finset.mem_insert_self _ _)) hk
    · apply Finset.min'_le
      apply Finset.mem_insert_of_mem
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, (search_iff w k).2 ⟨p, hp, hg⟩⟩

theorem padded_swap {n m : ℕ} (s' t : Fin n → Fin m) (a b : Fin n) :
    padded s' t ∘ Equiv.swap ((t a, Sum.inl a) : Cell n m) (t b, Sum.inl b) =
      padded (s' ∘ Equiv.swap a b) t := by
  funext x
  rcases x with ⟨c, i | j⟩
  · simp only [Function.comp, Equiv.swap_apply_def, Prod.mk.injEq, Sum.inl.injEq]
    split_ifs with h1 h2 <;> simp_all [padded, Equiv.swap_apply_def]
    split_ifs <;> simp_all
  · simp [Function.comp, Equiv.swap_apply_def, padded]

theorem exec_padded {n m : ℕ} (s' t : Fin n → Fin m) (p : List (Fin n × Fin n)) :
    Exec (padded s' t) (p.map fun ab => (((t ab.1, Sum.inl ab.1) : Cell n m),
      ((t ab.2, Sum.inl ab.2) : Cell n m))) = padded (Exec s' p) t := by
  induction p generalizing s' with
  | nil => rfl
  | cons ab xs ih =>
    obtain ⟨a, b⟩ := ab
    simp only [List.map_cons, Exec]
    rw [padded_swap, ih]

theorem padded_self {n m : ℕ} (t : Fin n → Fin m) : padded t t = fun x => x.1 := by
  funext x
  rcases x with ⟨c, i | j⟩
  · simp only [padded]; split_ifs with h <;> simp_all
  · rfl

theorem rowGrouped_rows {n m : ℕ} : RowGrouped (cellRank n) (fun x : Cell n m => x.1) := by
  intro x y z hxy hyz hxz
  dsimp only at *
  unfold RowLE at hxy hyz
  simp only [Fin.lt_def, Fin.ext_iff] at *
  omega

/-- GAP 2a (easy direction): Within s t k gives a grouping of padded s t, via i ↦ (t i, inl i). -/
theorem padded_of_within {n m : ℕ} (s t : Fin n → Fin m) (k : ℕ) (h : Within s t k) :
    ∃ p : List (Cell n m × Cell n m), p.length ≤ k ∧
      RowGrouped (cellRank n) (Exec (padded s t) p) := by
  obtain ⟨p, hp, he⟩ := h
  refine ⟨p.map fun ab => (((t ab.1, Sum.inl ab.1) : Cell n m),
      ((t ab.2, Sum.inl ab.2) : Cell n m)), by simpa using hp, ?_⟩
  rw [exec_padded, he, padded_self]
  exact rowGrouped_rows

def Good {X : Type*} (P : X → Prop) (x : X) (l : List (X × X)) : Prop :=
  ∀ ab ∈ l, P ab.1 ∧ P ab.2 ∧ ab.1 ≠ x ∧ ab.2 ≠ x

theorem listPerm_mem {X : Type*} [DecidableEq X] (P : X → Prop) (l : List (X × X))
    (hl : ∀ ab ∈ l, P ab.1 ∧ P ab.2) (z : X) (hz : P z) : P (listPerm l z) := by
  induction l with
  | nil => simpa [listPerm] using hz
  | cons ab rest ih =>
    have h1 := hl ab List.mem_cons_self
    have h2 := ih (fun c hc => hl c (List.mem_cons_of_mem _ hc))
    simp only [listPerm, List.map_cons, List.prod_cons, Equiv.Perm.coe_mul, Function.comp_apply]
    change P (Equiv.swap ab.1 ab.2 (listPerm rest z))
    rw [Equiv.swap_apply_def]
    split_ifs
    · exact h1.2
    · exact h1.1
    · exact h2

theorem stepAvoid {X : Type*} [DecidableEq X] (P : X → Prop) (x a b : X) (ha : a ≠ x) (hb : b ≠ x)
    (hPa : P a) (hPb : P b) (g : Equiv.Perm X) (L : ℕ)
    (H1 : g x = x → ∃ l : List (X × X), l.length ≤ L ∧ Good P x l ∧ listPerm l = g)
    (H2 : g x ≠ x → ∃ l : List (X × X), l.length + 1 ≤ L ∧ Good P x l ∧
      listPerm l = Equiv.swap x (g x) * g) :
    ((Equiv.swap a b * g) x = x → ∃ l : List (X × X), l.length ≤ L + 1 ∧ Good P x l ∧
        listPerm l = Equiv.swap a b * g) ∧
    ((Equiv.swap a b * g) x ≠ x → ∃ l : List (X × X), l.length + 1 ≤ L + 1 ∧ Good P x l ∧
        listPerm l = Equiv.swap x ((Equiv.swap a b * g) x) * (Equiv.swap a b * g)) := by
  have hsx : Equiv.swap a b x = x := Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm
  constructor
  · intro hf
    have hgx : g x = x := by
      have : Equiv.swap a b (g x) = Equiv.swap a b x := by
        rw [hsx]; simpa using hf
      exact (Equiv.swap a b).injective this
    obtain ⟨l, h1, h2, h3⟩ := H1 hgx
    refine ⟨(a, b) :: l, by simp; omega, ?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.1 hc with h | h
      · subst h; exact ⟨hPa, hPb, ha, hb⟩
      · exact h2 c h
    · simp only [listPerm, List.map_cons, List.prod_cons] at h3 ⊢
      rw [h3]
  · intro hf
    have hgx : g x ≠ x := by
      intro h; apply hf; simp [h, hsx]
    obtain ⟨l, h1, h2, h3⟩ := H2 hgx
    refine ⟨(a, b) :: l, by simp; omega, ?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.1 hc with h | h
      · subst h; exact ⟨hPa, hPb, ha, hb⟩
      · exact h2 c h
    · simp only [listPerm, List.map_cons, List.prod_cons] at h3 ⊢
      rw [h3]
      have key := Equiv.swap_apply_apply (Equiv.swap a b) x (g x)
      rw [hsx, Equiv.swap_inv] at key
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      rw [key]
      simp only [mul_assoc]
      rw [← mul_assoc (Equiv.swap a b) (Equiv.swap a b) g, Equiv.swap_mul_self, one_mul]

theorem stepHit {X : Type*} [DecidableEq X] (P : X → Prop) (x z : X) (hz : z ≠ x)
    (hPz : P z) (g : Equiv.Perm X) (hPg : P (g x)) (L : ℕ)
    (H1 : g x = x → ∃ l : List (X × X), l.length ≤ L ∧ Good P x l ∧ listPerm l = g)
    (H2 : g x ≠ x → ∃ l : List (X × X), l.length + 1 ≤ L ∧ Good P x l ∧
      listPerm l = Equiv.swap x (g x) * g) :
    ((Equiv.swap x z * g) x = x → ∃ l : List (X × X), l.length ≤ L + 1 ∧ Good P x l ∧
        listPerm l = Equiv.swap x z * g) ∧
    ((Equiv.swap x z * g) x ≠ x → ∃ l : List (X × X), l.length + 1 ≤ L + 1 ∧ Good P x l ∧
        listPerm l = Equiv.swap x ((Equiv.swap x z * g) x) * (Equiv.swap x z * g)) := by
  constructor
  · intro hf
    have hgx : g x = z := by
      have : Equiv.swap x z (g x) = Equiv.swap x z z := by
        rw [Equiv.swap_apply_right]; simpa using hf
      exact (Equiv.swap x z).injective this
    obtain ⟨l, h1, h2, h3⟩ := H2 (by rw [hgx]; exact hz)
    refine ⟨l, by omega, h2, ?_⟩
    rw [h3, hgx]
  · intro hf
    by_cases hgx : g x = x
    · obtain ⟨l, h1, h2, h3⟩ := H1 hgx
      refine ⟨l, by omega, h2, ?_⟩
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, hgx, Equiv.swap_apply_left]
      rw [← mul_assoc, Equiv.swap_mul_self, one_mul, h3]
    · obtain ⟨l, h1, h2, h3⟩ := H2 hgx
      have hwz : g x ≠ z := by
        intro h; apply hf; simp [h]
      refine ⟨(g x, z) :: l, by simp; omega, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.1 hc with h | h
        · subst h; exact ⟨hPg, hPz, hgx, hz⟩
        · exact h2 c h
      · simp only [listPerm, List.map_cons, List.prod_cons] at h3 ⊢
        rw [h3]
        simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne hgx hwz]
        rw [← mul_assoc, ← mul_assoc]
        congr 1
        have key := Equiv.swap_apply_apply (Equiv.swap x (g x)) x z
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hz hwz.symm, Equiv.swap_inv] at key
        rw [key]
        simp only [mul_assoc, Equiv.swap_mul_self, mul_one]

theorem keyA {X : Type*} [DecidableEq X] (P : X → Prop) (x : X) (l : List (X × X))
    (hl : ∀ ab ∈ l, P ab.1 ∧ P ab.2) (hx : P x) :
    (listPerm l x = x → ∃ l' : List (X × X), l'.length ≤ l.length ∧ Good P x l' ∧
        listPerm l' = listPerm l) ∧
    (listPerm l x ≠ x → ∃ l' : List (X × X), l'.length + 1 ≤ l.length ∧ Good P x l' ∧
        listPerm l' = Equiv.swap x (listPerm l x) * listPerm l) := by
  induction l with
  | nil =>
    refine ⟨fun _ => ⟨[], le_refl _, by simp [Good], rfl⟩, fun h => absurd ?_ h⟩
    simp [listPerm]
  | cons t rest ih =>
    obtain ⟨a, b⟩ := t
    have hab := hl (a, b) List.mem_cons_self
    have hrest : ∀ ab ∈ rest, P ab.1 ∧ P ab.2 := fun c hc => hl c (List.mem_cons_of_mem _ hc)
    obtain ⟨ih1, ih2⟩ := ih hrest
    have hf : listPerm ((a, b) :: rest) = Equiv.swap a b * listPerm rest := by
      simp [listPerm]
    have hPg : P (listPerm rest x) := listPerm_mem P rest hrest x hx
    simp only [hf, List.length_cons]
    by_cases hab_eq : a = b
    · subst hab_eq
      simp only [Equiv.swap_self, Equiv.Perm.refl_mul]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨l', h1, h2, h3⟩ := ih1 h; exact ⟨l', by omega, h2, h3⟩
      · obtain ⟨l', h1, h2, h3⟩ := ih2 h; exact ⟨l', by omega, h2, h3⟩
    by_cases hax : a = x
    · subst hax
      exact stepHit P a b (Ne.symm hab_eq) hab.2 _ hPg _ ih1 ih2
    by_cases hbx : b = x
    · subst hbx
      rw [Equiv.swap_comm]
      exact stepHit P b a hab_eq hab.1 _ hPg _ ih1 ih2
    exact stepAvoid P x a b hax hbx hab.1 hab.2 _ _ ih1 ih2

theorem comp_swap_eq {X C : Type*} [DecidableEq X] (u : X → C) (x y : X) (h : u x = u y) :
    u ∘ ⇑(Equiv.swap x y) = u := by
  funext z
  simp only [Function.comp_apply, Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, h]
  · rw [h2, h]
  · rfl

theorem elimE {X C : Type*} [DecidableEq X] (u v : X → C) (Q R : X → Prop) (x : X)
    (hQR : ∀ y, Q y → R y ∨ y = x) (hx : R x ∨ u x = v x) (hQx : Q x)
    (l : List (X × X)) (hl : ∀ ab ∈ l, Q ab.1 ∧ Q ab.2) (he : Exec u l = v) :
    ∃ l' : List (X × X), l'.length ≤ l.length ∧ (∀ ab ∈ l', R ab.1 ∧ R ab.2) ∧ Exec u l' = v := by
  by_cases hRx : R x
  · refine ⟨l, le_refl _, fun ab hab => ?_, he⟩
    have h := hl ab hab
    constructor
    · rcases hQR _ h.1 with h' | h'
      · exact h'
      · rw [h']; exact hRx
    · rcases hQR _ h.2 with h' | h'
      · exact h'
      · rw [h']; exact hRx
  have hux : u x = v x := hx.resolve_left hRx
  have good : ∀ l' : List (X × X), Good Q x l' → ∀ ab ∈ l', R ab.1 ∧ R ab.2 := by
    intro l' hg ab hab
    obtain ⟨g1, g2, g3, g4⟩ := hg ab hab
    exact ⟨(hQR _ g1).resolve_right g3, (hQR _ g2).resolve_right g4⟩
  rw [exec_eq] at he
  obtain ⟨k1, k2⟩ := keyA Q x l hl hQx
  by_cases hfx : listPerm l x = x
  · obtain ⟨l', h1, h2, h3⟩ := k1 hfx
    exact ⟨l', h1, good l' h2, by rw [exec_eq, h3, he]⟩
  · obtain ⟨l', h1, h2, h3⟩ := k2 hfx
    refine ⟨l', by omega, good l' h2, ?_⟩
    rw [exec_eq, h3, Equiv.Perm.coe_mul, ← Function.comp_assoc, comp_swap_eq, he]
    rw [hux]
    exact (congrFun he x).symm

theorem restrictP {X C : Type*} [DecidableEq X] (v : X → C) (p : List (X × X)) :
    ∀ (u : X → C) (P : X → Prop), (∀ x, ¬ P x → u x = v x) → Exec u p = v →
    ∃ q : List (X × X), q.length ≤ p.length ∧ (∀ ab ∈ q, P ab.1 ∧ P ab.2) ∧ Exec u q = v := by
  induction p with
  | nil => intro u P _ he; exact ⟨[], le_refl _, by simp, he⟩
  | cons ab rest ih =>
    obtain ⟨a, b⟩ := ab
    intro u P hY he
    have hY' : ∀ x, ¬ (P x ∨ x = a ∨ x = b) → (u ∘ Equiv.swap a b) x = v x := by
      intro x hx
      push Not at hx
      simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hx.2.1 hx.2.2]
      exact hY x hx.1
    obtain ⟨q, hq1, hq2, hq3⟩ := ih (u ∘ Equiv.swap a b) _ hY' he
    have hw : ∀ ab ∈ (a, b) :: q, (P ab.1 ∨ ab.1 = a ∨ ab.1 = b) ∧ (P ab.2 ∨ ab.2 = a ∨ ab.2 = b) := by
      intro c hc
      rcases List.mem_cons.1 hc with h | h
      · subst h; simp
      · exact hq2 c h
    have hE : Exec u ((a, b) :: q) = v := hq3
    obtain ⟨q2, r1, r2, r3⟩ := elimE u v (fun y => P y ∨ y = a ∨ y = b) (fun y => P y ∨ y = b) a
      (fun y hy => by tauto) (by by_cases h : P a; exact Or.inl (Or.inl h); exact Or.inr (hY a h))
      (by simp) _ hw hE
    obtain ⟨q3, s1, s2, s3⟩ := elimE u v (fun y => P y ∨ y = b) P b
      (fun y hy => hy) (by by_cases h : P b; exact Or.inl h; exact Or.inr (hY b h))
      (by simp) _ r2 r3
    refine ⟨q3, ?_, s2, s3⟩
    simp only [List.length_cons] at r1 ⊢
    omega

theorem moved_card {X : Type*} [DecidableEq X] [Fintype X] (p : List (X × X)) :
    (Finset.univ.filter fun x => listPerm p x ≠ x).card ≤ 2 * p.length := by
  induction p with
  | nil => simp [listPerm]
  | cons ab rest ih =>
    obtain ⟨a, b⟩ := ab
    have hsub : (Finset.univ.filter fun x => listPerm ((a, b) :: rest) x ≠ x) ⊆
        insert a (insert b (Finset.univ.filter fun x => listPerm rest x ≠ x)) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hx ⊢
      by_contra hc
      push Not at hc
      apply hx
      have : listPerm ((a, b) :: rest) = Equiv.swap a b * listPerm rest := by simp [listPerm]
      rw [this, Equiv.Perm.coe_mul, Function.comp_apply, hc.2.2]
      exact Equiv.swap_apply_of_ne_of_ne hc.1 hc.2.1
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_insert_le _ _
      _ ≤ _ := Nat.succ_le_succ (Finset.card_insert_le _ _)
      _ ≤ _ := by simp only [List.length_cons]; omega

theorem rows_of {n m : ℕ} (F : Cell n m → Fin m) (ρ : Equiv.Perm (Cell n m))
    (hF : ∀ z, F z = (ρ z).1) (hg : RowGrouped (cellRank n) F)
    (hguard : ∀ c : Fin m, ∃ g : Cell n m, g.1 = c ∧ F g = c) :
    F = fun x => x.1 := by
  have hcard : ∀ c : Fin m, (Finset.univ.filter fun z => F z = c).card =
      (Finset.univ.filter fun z : Cell n m => z.1 = c).card := by
    intro c
    have : (Finset.univ.filter fun z => F z = c) =
        (Finset.univ.filter fun z : Cell n m => z.1 = c).map ρ.symm.toEmbedding := by
      ext z
      simp [Finset.mem_map_equiv, hF]
    rw [this, Finset.card_map]
  have main : ∀ N : ℕ, ∀ y : Cell n m, y.1.val = N → F y = y.1 := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro y hy
      by_contra hne
      set d := F y with hd
      rcases lt_or_gt_of_ne (fun h : d.val = y.1.val => hne (Fin.ext h)) with hlt | hgt
      · -- d below the row of y: row d is already all d, so it is all of colour d
        have hsub : (Finset.univ.filter fun z : Cell n m => z.1 = d) ⊆
            (Finset.univ.filter fun z => F z = d) := by
          intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          rw [ih z.1.val (by rw [hz]; omega) z rfl, hz]
        have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq (hcard d))
        have hy' : y ∈ (Finset.univ.filter fun z => F z = d) := by simp [hd]
        rw [← heq] at hy'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy'
        rw [hy'] at hlt
        exact lt_irrefl _ hlt
      · obtain ⟨gc, hgc1, hgc2⟩ := hguard y.1
        obtain ⟨gd, hgd1, hgd2⟩ := hguard d
        by_cases hyg : RowLE (cellRank n) y gc
        · have h2 : RowLE (cellRank n) gc gd := by
            left; rw [hgc1, hgd1]; exact Fin.lt_def.2 hgt
          have := hg y gc gd hyg h2 (by rw [hgd2])
          rw [hgc2] at this
          exact hne this.symm
        · have h3 : RowLE (cellRank n) gc y := by
            unfold RowLE at hyg ⊢
            right
            refine ⟨hgc1, ?_⟩
            push Not at hyg
            have := hyg.2 (hgc1.symm)
            omega
          have hsub : (Finset.univ.filter fun z => F z = y.1) ⊆
              (Finset.univ.filter fun z : Cell n m => z.1 = y.1).erase y := by
            intro z hz
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hz ⊢
            have hzc : ¬ z.1.val < y.1.val := by
              intro hlt2
              have := ih z.1.val (by omega) z rfl
              rw [hz] at this
              rw [this] at hlt2
              exact lt_irrefl _ hlt2
            have hnyz : ¬ RowLE (cellRank n) y z := by
              intro hyz
              have := hg gc y z h3 hyz (by rw [hgc2, hz])
              rw [hgc2] at this
              exact hne this
            unfold RowLE at hnyz
            push Not at hnyz
            have hz1 : z.1 = y.1 := by
              apply Fin.ext
              have := hnyz.1
              rw [Fin.le_def] at this
              omega
            refine ⟨?_, hz1⟩
            rintro rfl
            have := hnyz.2 rfl
            omega
          have hlt3 : (Finset.univ.filter fun z => F z = y.1).card <
              (Finset.univ.filter fun z : Cell n m => z.1 = y.1).card :=
            lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem (by simp))
          rw [hcard] at hlt3
          exact lt_irrefl _ hlt3
  funext y
  exact main _ y rfl

theorem final_is_rows {n m : ℕ} (s t : Fin n → Fin m) (hst : ∃ π : Equiv.Perm (Fin n), s = t ∘ π)
    (p : List (Cell n m × Cell n m)) (hp : p.length ≤ n)
    (hg : RowGrouped (cellRank n) (Exec (padded s t) p)) :
    Exec (padded s t) p = fun x => x.1 := by
  obtain ⟨π, hπ⟩ := hst
  obtain ⟨l0, -, hl0⟩ := swap_list_of_perm π
  have h1 := exec_padded (m := m) t t l0
  rw [exec_eq t l0, hl0, ← hπ, padded_self, exec_eq] at h1
  refine rows_of _ (listPerm (l0.map fun ab => (((t ab.1, Sum.inl ab.1) : Cell n m),
    ((t ab.2, Sum.inl ab.2) : Cell n m))) * listPerm p) ?_ hg ?_
  · intro z
    rw [exec_eq, ← h1]
    rfl
  · intro c
    by_contra hc
    push Not at hc
    have hsub : (Finset.univ.image fun j : Fin (2*n+1) => ((c, Sum.inr j) : Cell n m)) ⊆
        Finset.univ.filter fun x => listPerm p x ≠ x := by
      intro g hg'
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hg'
      obtain ⟨j, rfl⟩ := hg'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro hfix
      apply hc (c, Sum.inr j) rfl
      rw [exec_eq]
      simp only [Function.comp_apply, hfix]
      rfl
    have hc1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (by intro a b h; simpa using h)] at hc1
    have h4 := le_trans hc1 (moved_card p)
    have hc2 : (Finset.univ : Finset (Fin (2*n+1))).card = 2*n+1 := by simp
    omega

theorem restrict_swaps {X C : Type*} [DecidableEq X] [Fintype X] (u v : X → C) (Y : Finset X)
    (hY : ∀ x, x ∉ Y → u x = v x) (p : List (X × X)) (hp : Exec u p = v) :
    ∃ q : List (X × X), q.length ≤ p.length ∧ (∀ ab ∈ q, ab.1 ∈ Y ∧ ab.2 ∈ Y) ∧ Exec u q = v :=
  restrictP v p u (fun x => x ∈ Y) hY hp

theorem pull_list {n m : ℕ} (t : Fin n → Fin m) (q : List (Cell n m × Cell n m))
    (hq : ∀ ab ∈ q, ab.1 ∈ Finset.univ.image (fun i : Fin n => ((t i, Sum.inl i) : Cell n m)) ∧
      ab.2 ∈ Finset.univ.image (fun i : Fin n => ((t i, Sum.inl i) : Cell n m))) :
    ∃ q' : List (Fin n × Fin n), q'.length = q.length ∧
      q'.map (fun ab => (((t ab.1, Sum.inl ab.1) : Cell n m), ((t ab.2, Sum.inl ab.2) : Cell n m))) = q := by
  induction q with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons ab xs ih =>
    obtain ⟨q', h1, h2⟩ := ih (fun x hx => hq x (List.mem_cons_of_mem _ hx))
    obtain ⟨ha, hb⟩ := hq ab (List.mem_cons_self)
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha hb
    obtain ⟨i, hi⟩ := ha
    obtain ⟨j, hj⟩ := hb
    refine ⟨(i, j) :: q', by simp [h1], ?_⟩
    simp only [List.map_cons, h2, hi, hj]

theorem within_of_padded {n m : ℕ} (s t : Fin n → Fin m) (hst : ∃ π : Equiv.Perm (Fin n), s = t ∘ π)
    (k : ℕ) (hk : k ≤ n)
    (h : ∃ p : List (Cell n m × Cell n m), p.length ≤ k ∧
      RowGrouped (cellRank n) (Exec (padded s t) p)) : Within s t k := by
  obtain ⟨p, hp, hg⟩ := h
  have hrows := final_is_rows s t hst p (hp.trans hk) hg
  have hY : ∀ x, x ∉ Finset.univ.image (fun i : Fin n => ((t i, Sum.inl i) : Cell n m)) →
      padded s t x = x.1 := by
    rintro ⟨c, i | j⟩ hx
    · simp only [padded]
      split_ifs with h
      · exfalso; apply hx; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨i, by rw [h]⟩
      · rfl
    · rfl
  obtain ⟨q, hq, hqY, hqe⟩ := restrict_swaps (padded s t) (fun x => x.1) _ hY p hrows
  obtain ⟨q', h1, h2⟩ := pull_list t q hqY
  refine ⟨q', by omega, ?_⟩
  rw [← h2, exec_padded] at hqe
  funext i
  have := congrFun hqe (t i, Sum.inl i)
  simpa [padded] using this

/-- The exact minimum for arbitrary words and a reduction for unrestricted block order. -/
theorem main_proof :
    (∀ {n m : ℕ} (w : Fin n → Fin m),
      IsLeast {k : ℕ | ∃ p : List (Fin n × Fin n), p.length ≤ k ∧ Grouped (Exec w p)} (minimum w)) ∧
    ∀ {n m : ℕ} (s t : Fin n → Fin m), (∃ π : Equiv.Perm (Fin n), s = t ∘ π) →
      ∀ k : ℕ, k ≤ n → Fintype.card (Cell n m) = m * (3*n+1) ∧
        ((∃ p : List (Cell n m × Cell n m), p.length ≤ k ∧
            RowGrouped (cellRank n) (Exec (padded s t) p)) ↔ Within s t k) := by
  refine ⟨fun w => conj1 w, ?_⟩
  intro n m s t hst k hk
  refine ⟨?_, ⟨fun h => within_of_padded s t hst k hk h, padded_of_within s t k⟩⟩
  simp only [Cell, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  ring



end OMA.S_mo_358849

theorem OMA.solution : type_of% @OMA.S_mo_358849.main :=
  OMA.S_mo_358849.main_proof
