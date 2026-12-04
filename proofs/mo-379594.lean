import OMAStatements.S_mo_379594

namespace OMA.X_mo_379594

open OMA.S_mo_379594

abbrev X := ℕ → ℕ

def Bs (t : ℕ → ℕ) (len k : ℕ) : Set X := {x | (∃ i < len, x i ≠ t i) ∨ x len < k}

def A : Set (Set X) := {W | ∀ x ∈ W, ∃ t len k, x ∈ Bs t len k ∧ Bs t len k ⊆ W}

lemma A_union (S : Set (Set X)) (hS : S ⊆ A) : ⋃₀ S ∈ A := by
  intro x hx
  obtain ⟨W, hW, hxW⟩ := hx
  obtain ⟨t, len, k, h1, h2⟩ := hS hW x hxW
  exact ⟨t, len, k, h1, h2.trans (Set.subset_sUnion_of_mem hW)⟩

lemma Bs_mem_A (t : ℕ → ℕ) (len k : ℕ) : Bs t len k ∈ A :=
  fun x hx => ⟨t, len, k, hx, Set.Subset.rfl⟩

lemma Bs_mono (t : ℕ → ℕ) (len : ℕ) {k k' : ℕ} (h : k ≤ k') : Bs t len k ⊆ Bs t len k' := by
  intro x hx
  rcases hx with hx | hx
  · exact Or.inl hx
  · exact Or.inr (lt_of_lt_of_le hx h)

noncomputable def bound (t : ℕ → ℕ) (len : ℕ) (V : Set (Set X)) : ℕ := by
  classical
  exact if h : ∃ k, ∀ W ∈ V, W ⊆ Bs t len k then Nat.find h else 0

lemma bound_spec (t : ℕ → ℕ) (len : ℕ) (V : Set (Set X))
    (h : ∃ k, ∀ W ∈ V, W ⊆ Bs t len k) : ∀ W ∈ V, W ⊆ Bs t len (bound t len V) := by
  classical
  have : bound t len V = Nat.find h := by simp only [bound, dif_pos h]
  rw [this]
  exact Nat.find_spec h

noncomputable def stepT (p : (ℕ → ℕ) × ℕ) (V : Set (Set X)) : (ℕ → ℕ) × ℕ :=
  (Function.update p.1 p.2 (bound p.1 p.2 V), p.2 + 1)

noncomputable def T (l : List (Set (Set X))) : (ℕ → ℕ) × ℕ := l.foldl stepT (fun _ => 0, 0)

noncomputable def sigma (l : List (Set (Set X))) : Set (Set X) :=
  Set.range (fun k => Bs (T l).1 (T l).2 k)

lemma sigma_cover (l : List (Set (Set X))) : IsCover A (sigma l) := by
  constructor
  · rintro W ⟨k, rfl⟩
    exact Bs_mem_A _ _ _
  · ext x
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    exact ⟨_, ⟨x (T l).2 + 1, rfl⟩, Or.inr (Nat.lt_succ_self _)⟩

lemma one_wins : OneWins A := by
  refine ⟨sigma, sigma_cover, ?_⟩
  intro V hV
  let P : ℕ → (ℕ → ℕ) × ℕ := fun n => T ((List.range n).map V)
  have hP : ∀ n, P (n + 1) = stepT (P n) (V n) := by
    intro n
    simp only [P, T, List.range_succ, List.map_append, List.foldl_append, List.map_cons,
      List.map_nil, List.foldl_cons, List.foldl_nil]
  have hlen : ∀ n, (P n).2 = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [hP]; simp only [stepT]; rw [ih]
  let y : X := fun i => (P (i + 1)).1 i
  have hstab : ∀ n, ∀ i < n, (P n).1 i = y i := by
    intro n
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with h | h
      · rw [hP]
        simp only [stepT]
        rw [Function.update_of_ne (by rw [hlen]; omega)]
        exact ih i h
      · subst h; rfl
  have key : ∀ n, ∀ W ∈ V n, y ∉ W := by
    intro n W hW hy
    obtain ⟨hsub, hfin⟩ := hV n
    have hsub' : V n ⊆ Set.range (fun k => Bs (P n).1 (P n).2 k) := hsub
    have hex : ∃ k, ∀ W ∈ V n, W ⊆ Bs (P n).1 (P n).2 k := by
      classical
      let kf : Set X → ℕ := fun W =>
        if h : ∃ k, Bs (P n).1 (P n).2 k = W then Nat.find h else 0
      refine ⟨hfin.toFinset.sup kf, fun W hW => ?_⟩
      have h : ∃ k, Bs (P n).1 (P n).2 k = W := hsub' hW
      have hk : kf W = Nat.find h := by simp only [kf, dif_pos h]
      have e1 : Bs (P n).1 (P n).2 (kf W) = W := by rw [hk]; exact Nat.find_spec h
      rw [← e1]
      exact Bs_mono _ _ (Finset.le_sup (f := kf) (hfin.mem_toFinset.2 hW))
    have hb := bound_spec _ _ _ hex W hW hy
    have hyn : y n = bound (P n).1 (P n).2 (V n) := by
      show (P (n + 1)).1 n = _
      rw [hP]
      simp only [stepT]
      rw [hlen, Function.update_self]
    rcases hb with ⟨i, hi, hne⟩ | hlt
    · rw [hlen] at hi
      exact hne (hstab n i hi).symm
    · rw [hlen] at hlt
      rw [hlen] at hyn
      omega
  intro h
  have hy : y ∈ ⋃₀ ⋃ n, V n := h ▸ Set.mem_univ y
  obtain ⟨W, hW, hyW⟩ := hy
  rw [Set.mem_iUnion] at hW
  obtain ⟨n, hWn⟩ := hW
  exact key n W hWn hyW

abbrev St := (ℕ → ℕ) × ℕ × ℕ

def Cone (s : St) : Set X := {x | (∀ i < s.2.1, x i = s.1 i) ∧ s.2.2 ≤ x s.2.1}

def ptOf (s : St) : X := fun i => if i < s.2.1 then s.1 i else if i = s.2.1 then s.2.2 else 0

noncomputable def pickW (U : Set (Set X)) (p : X) : Set X := by
  classical
  exact if h : ∃ W ∈ U, p ∈ W then Classical.choose h else ∅

lemma pickW_spec (U : Set (Set X)) (hU : ⋃₀ U = Set.univ) (p : X) :
    pickW U p ∈ U ∧ p ∈ pickW U p := by
  classical
  have h : ∃ W ∈ U, p ∈ W := by
    have : p ∈ ⋃₀ U := hU ▸ Set.mem_univ p
    simpa using this
  have e : pickW U p = Classical.choose h := by simp only [pickW, dif_pos h]
  rw [e]
  exact Classical.choose_spec h

noncomputable def pickB (W : Set X) (p : X) : St := by
  classical
  exact if h : ∃ b : St, p ∈ Bs b.1 b.2.1 b.2.2 ∧ Bs b.1 b.2.1 b.2.2 ⊆ W
    then Classical.choose h else (fun _ => 0, 0, 0)

lemma pickB_spec (W : Set X) (hW : W ∈ A) (p : X) (hp : p ∈ W) :
    p ∈ Bs (pickB W p).1 (pickB W p).2.1 (pickB W p).2.2 ∧
      Bs (pickB W p).1 (pickB W p).2.1 (pickB W p).2.2 ⊆ W := by
  classical
  obtain ⟨t, len, k, h1, h2⟩ := hW p hp
  have h : ∃ b : St, p ∈ Bs b.1 b.2.1 b.2.2 ∧ Bs b.1 b.2.1 b.2.2 ⊆ W := ⟨(t, len, k), h1, h2⟩
  have e : pickB W p = Classical.choose h := by simp only [pickB, dif_pos h]
  rw [e]
  exact Classical.choose_spec h

noncomputable def upd (s b : St) : St := by
  classical
  exact if s.2.1 < b.2.1 ∧ ∀ i < s.2.1, b.1 i = s.1 i then b else (s.1, s.2.1, s.2.2 + 1)

noncomputable def nxt (U : Set (Set X)) (s : St) : St :=
  upd s (pickB (pickW U (ptOf s)) (ptOf s))

lemma upd_cone (s b : St) (hb : ptOf s ∈ Bs b.1 b.2.1 b.2.2) (x : X) (hx : x ∈ Cone s)
    (hxb : x ∉ Bs b.1 b.2.1 b.2.2) : x ∈ Cone (upd s b) := by
  classical
  obtain ⟨t, len, m⟩ := s
  obtain ⟨t', len', k'⟩ := b
  simp only [Bs, Set.mem_setOf_eq, not_or, not_exists, not_and, not_not, not_lt] at hxb
  obtain ⟨hx1, hx2⟩ := hxb
  obtain ⟨hc1, hc2⟩ := hx
  simp only at hc1 hc2 hx1 hx2 hb
  unfold upd
  simp only
  split_ifs with hc
  · exact ⟨hx1, hx2⟩
  · refine ⟨hc1, ?_⟩
    simp only
    rcases Nat.lt_or_ge m (x len) with hlt | hge
    · omega
    exfalso
    have hxm : x len = m := le_antisymm hge hc2
    have hp_lt : ∀ i < len, ptOf (t, len, m) i = t i := by
      intro i hi; simp [ptOf, hi]
    have hp_len : ptOf (t, len, m) len = m := by simp [ptOf]
    have hagree : ∀ i ≤ len, ptOf (t, len, m) i = x i := by
      intro i hi
      rcases lt_or_eq_of_le hi with h | h
      · rw [hp_lt i h, hc1 i h]
      · rw [h, hp_len, hxm]
    have hbad : len < len' → False := by
      intro hll
      apply hc
      refine ⟨hll, fun i hi => ?_⟩
      rw [← hx1 i (lt_trans hi hll), hc1 i hi]
    rcases hb with ⟨i, hi, hne⟩ | hlt
    · by_cases hil : i ≤ len
      · exact hne (by rw [hagree i hil, hx1 i hi])
      · exact hbad (by omega)
    · rcases lt_trichotomy len' len with h | h | h
      · have := hagree len' h.le
        omega
      · subst h
        have := hagree len' le_rfl
        omega
      · exact hbad h

noncomputable def st (U : ℕ → Set (Set X)) : ℕ → St
  | 0 => (fun _ => 0, 0, 0)
  | n + 1 => nxt (U (n + 1)) (st U n)

lemma st_inv (U : ℕ → Set (Set X)) (hU : ∀ n, IsCover A (U n)) (x : X) :
    ∀ n, (∀ j < n, x ∉ pickW (U (j + 1)) (ptOf (st U j))) → x ∈ Cone (st U n) := by
  intro n
  induction n with
  | zero => intro _; exact ⟨fun i hi => absurd hi (Nat.not_lt_zero i), Nat.zero_le _⟩
  | succ n ih =>
    intro hj
    have hc := ih (fun j hj' => hj j (by omega))
    have hW := pickW_spec (U (n + 1)) (hU (n + 1)).2 (ptOf (st U n))
    have hB := pickB_spec _ ((hU (n + 1)).1 hW.1) _ hW.2
    show x ∈ Cone (upd (st U n) _)
    refine upd_cone _ _ hB.1 x hc ?_
    intro hxB
    exact hj n (Nat.lt_succ_self n) (hB.2 hxB)

lemma upd_len (s b : St) : s.2.1 ≤ (upd s b).2.1 ∧ ∀ i < s.2.1, (upd s b).1 i = s.1 i := by
  classical
  unfold upd
  split_ifs with hc
  · exact ⟨hc.1.le, hc.2⟩
  · exact ⟨le_rfl, fun _ _ => rfl⟩

lemma st_chain (U : ℕ → Set (Set X)) (n : ℕ) :
    ∀ k, (st U n).2.1 ≤ (st U (n + k)).2.1 ∧ ∀ i < (st U n).2.1, (st U (n + k)).1 i = (st U n).1 i := by
  intro k
  induction k with
  | zero => exact ⟨le_rfl, fun _ _ => rfl⟩
  | succ k ih =>
    have h := upd_len (st U (n + k)) (pickB (pickW (U (n + k + 1)) (ptOf (st U (n + k))))
      (ptOf (st U (n + k))))
    have e : st U (n + (k + 1)) = upd (st U (n + k)) (pickB (pickW (U (n + k + 1))
      (ptOf (st U (n + k)))) (ptOf (st U (n + k)))) := rfl
    rw [e]
    refine ⟨ih.1.trans h.1, fun i hi => ?_⟩
    rw [h.2 i (lt_of_lt_of_le hi ih.1), ih.2 i hi]

lemma upd_phi (s b : St) (M : ℕ) (hm : s.2.2 ≤ M) :
    s.2.1 * (M + 1) + s.2.2 + 1 ≤ (upd s b).2.1 * (M + 1) + (upd s b).2.2 := by
  classical
  unfold upd
  split_ifs with hc
  · have h1 : (s.2.1 + 1) * (M + 1) ≤ b.2.1 * (M + 1) := Nat.mul_le_mul_right _ hc.1
    nlinarith
  · simp only
    omega

lemma sfin : SFin A := by
  classical
  intro U hU
  let s := st U
  let y : X := fun i => if h : ∃ n, i < (s n).2.1 then (s (Nat.find h)).1 i else 0
  let W0 := pickW (U 0) y
  refine ⟨fun n => if n = 0 then {W0} else {pickW (U n) (ptOf (s (n - 1)))}, ?_, ?_⟩
  · intro n
    by_cases hn : n = 0
    · subst hn
      simp only [if_true]
      exact ⟨Set.singleton_subset_iff.2 (pickW_spec (U 0) (hU 0).2 y).1, Set.finite_singleton _⟩
    · simp only [hn, if_false]
      exact ⟨Set.singleton_subset_iff.2 (pickW_spec (U n) (hU n).2 _).1, Set.finite_singleton _⟩
  · ext x
    simp only [Set.mem_univ, iff_true]
    by_contra hx
    have hmem : ∀ n, ∀ W ∈ (if n = 0 then ({W0} : Set (Set X))
        else {pickW (U n) (ptOf (s (n - 1)))}), x ∉ W := by
      intro n W hW hxW
      exact hx ⟨W, Set.mem_iUnion.2 ⟨n, hW⟩, hxW⟩
    have hxW : ∀ j, x ∉ pickW (U (j + 1)) (ptOf (st U j)) := by
      intro j h
      exact hmem (j + 1) _ (by simp <;> rfl) h
    have hcone : ∀ n, x ∈ Cone (s n) := fun n => st_inv U hU x n (fun j _ => hxW j)
    by_cases hub : ∀ i, ∃ n, i < (s n).2.1
    · have hxy : x = y := by
        funext i
        have h := hub i
        have e : y i = (s (Nat.find h)).1 i := by simp only [y, dif_pos h]
        rw [e]
        exact (hcone (Nat.find h)).1 i (Nat.find_spec h)
      apply hmem 0 W0 (by simp)
      rw [hxy]
      exact (pickW_spec (U 0) (hU 0).2 y).2
    · push Not at hub
      obtain ⟨L, hL⟩ := hub
      let M := ∑ l ∈ Finset.range (L + 1), x l
      have hm : ∀ n, (s n).2.2 ≤ M := by
        intro n
        have h1 := (hcone n).2
        have h2 : x (s n).2.1 ≤ M :=
          Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.2 (Nat.lt_succ_of_le (hL n)))
        omega
      have hphi : ∀ n, n ≤ (s n).2.1 * (M + 1) + (s n).2.2 := by
        intro n
        induction n with
        | zero => exact Nat.zero_le _
        | succ n ih =>
          have := upd_phi (s n) (pickB (pickW (U (n + 1)) (ptOf (s n))) (ptOf (s n))) M (hm n)
          have e : s (n + 1) = upd (s n) (pickB (pickW (U (n + 1)) (ptOf (s n))) (ptOf (s n))) := rfl
          rw [e]
          omega
      have h1 := hphi (L * (M + 1) + M + 1)
      have h2 := hL (L * (M + 1) + M + 1)
      have h3 := hm (L * (M + 1) + M + 1)
      have : (s (L * (M + 1) + M + 1)).2.1 * (M + 1) ≤ L * (M + 1) := Nat.mul_le_mul_right _ h2
      omega

end OMA.X_mo_379594

theorem OMA.solution : type_of% @OMA.S_mo_379594.main :=
  ⟨ℕ → ℕ, OMA.X_mo_379594.A, OMA.X_mo_379594.A_union, OMA.X_mo_379594.one_wins,
    OMA.X_mo_379594.sfin⟩
