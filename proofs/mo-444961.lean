import OMAStatements.S_mo_444961

open OMA.S_mo_444961

private theorem radoEdge_symm (u v : Nat) : radoEdge u v ↔ radoEdge v u := by
  unfold radoEdge
  exact ⟨fun h => h.elim Or.inr Or.inl, fun h => h.elim Or.inr Or.inl⟩

private theorem radoEdge_irrefl (u : Nat) : ¬ radoEdge u u := by
  unfold radoEdge
  intro h
  rcases h with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> exact Nat.lt_irrefl u hlt

private def listMax (l : List Nat) : Nat :=
  l.foldl Nat.max 0

private theorem foldl_max_init_le (l : List Nat) (init : Nat) :
    init ≤ l.foldl Nat.max init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl init
  | cons y ys ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left init y) (ih (Nat.max init y))

private theorem foldl_max_mem_le (l : List Nat) (init x : Nat) (hx : x ∈ l) :
    x ≤ l.foldl Nat.max init := by
  induction l generalizing init with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    cases List.mem_cons.mp hx with
    | inl hxy =>
      rw [hxy]
      exact Nat.le_trans (Nat.le_max_right init y) (foldl_max_init_le ys (Nat.max init y))
    | inr hxs =>
      exact ih (Nat.max init y) hxs

private def bitMask (l : List Nat) : Nat :=
  l.foldl (fun acc a => acc ||| (1 <<< a)) 0

private theorem testBit_one_shiftLeft_iff (a u : Nat) :
    Nat.testBit (1 <<< a) u = true ↔ u = a := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq]
  exact ⟨Eq.symm, Eq.symm⟩

private theorem testBit_foldl_or_iff (l : List Nat) (init u : Nat) :
    Nat.testBit (l.foldl (fun acc a => acc ||| (1 <<< a)) init) u = true ↔
      Nat.testBit init u = true ∨ u ∈ l := by
  induction l generalizing init with
  | nil =>
    simp only [List.foldl_nil, List.not_mem_nil, or_false]
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rw [ih (init ||| (1 <<< y)), Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft_iff]
    constructor
    · intro h
      rcases h with (h1 | h2) | h3
      · exact Or.inl h1
      · exact Or.inr (h2 ▸ List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem y h3)
    · intro h
      rcases h with h1 | hmem
      · exact Or.inl (Or.inl h1)
      · cases List.mem_cons.mp hmem with
        | inl heq => exact Or.inl (Or.inr heq)
        | inr htail => exact Or.inr htail

private theorem two_pow_le_of_testBit_true (x n : Nat) (h : Nat.testBit x n = true) :
    2 ^ n ≤ x := by
  cases Nat.lt_or_ge x (2 ^ n) with
  | inl hlt =>
    have hf : Nat.testBit x n = false := Nat.testBit_lt_two_pow hlt
    rw [hf] at h
    exact Bool.noConfusion h
  | inr hle => exact hle

private theorem rado_extension_strong (A B : List Nat) (hdisj : ∀ a ∈ A, a ∉ B) :
    ∃ x : Nat, (∀ a ∈ A, a < x ∧ radoEdge x a) ∧ (∀ b ∈ B, b < x ∧ ¬ radoEdge x b) := by
  let N : Nat := listMax (A ++ B) + 1
  let x : Nat := (1 <<< N) ||| bitMask A
  have hxN : Nat.testBit x N = true := by
    rw [Nat.testBit_or, Bool.or_eq_true]
    exact Or.inl ((testBit_one_shiftLeft_iff N N).mpr rfl)
  have hNx : N < x := by
    have h1 : 2 ^ N ≤ x := two_pow_le_of_testBit_true x N hxN
    have h2 : N < 2 ^ N := Nat.lt_two_pow_self
    exact Nat.lt_of_lt_of_le h2 h1
  have hlt_of_mem : ∀ u, u ∈ A ++ B → u < N := by
    intro u hu
    exact Nat.lt_succ_of_le (foldl_max_mem_le (A ++ B) 0 u hu)
  have hbit_iff : ∀ u, u < N → (Nat.testBit x u = true ↔ u ∈ A) := by
    intro u hu
    rw [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft_iff]
    unfold bitMask
    rw [testBit_foldl_or_iff, Nat.zero_testBit]
    constructor
    · intro h
      rcases h with heq | (h0 | hmem)
      · exact False.elim (Nat.ne_of_lt hu heq)
      · exact Bool.noConfusion h0
      · exact hmem
    · intro hmem
      exact Or.inr (Or.inr hmem)
  refine ⟨x, ?_, ?_⟩
  · intro a ha
    have haN : a < N := hlt_of_mem a (List.mem_append_left B ha)
    have hax : a < x := Nat.lt_trans haN hNx
    refine ⟨hax, ?_⟩
    exact Or.inr ⟨hax, (hbit_iff a haN).mpr ha⟩
  · intro b hb
    have hbN : b < N := hlt_of_mem b (List.mem_append_right A hb)
    have hbx : b < x := Nat.lt_trans hbN hNx
    refine ⟨hbx, ?_⟩
    intro hedge
    rcases hedge with ⟨hxb, _⟩ | ⟨_, hbit⟩
    · exact Nat.lt_asymm hbx hxb
    · have hbA : b ∈ A := (hbit_iff b hbN).mp hbit
      exact hdisj b hbA hb

private theorem rado_shattering (n : Nat) :
    ∃ a : Fin n → Nat, ∀ S : Fin n → Bool, ∃ b : Nat,
      ∀ i : Fin n, radoEdge (a i) b ↔ S i = true := by
  refine ⟨fun i => i.val, fun S => ?_⟩
  let A : List Nat := (List.finRange n).filterMap (fun i => if S i then some i.val else none)
  let B : List Nat := (List.finRange n).filterMap (fun i => if S i then none else some i.val)
  have hmemA : ∀ v, v ∈ A ↔ ∃ i : Fin n, i.val = v ∧ S i = true := by
    intro v
    constructor
    · intro hv
      rcases List.mem_filterMap.mp hv with ⟨i, _, hi⟩
      cases hSi : S i with
      | true =>
        rw [hSi] at hi
        simp only [ite_true, Option.some.injEq] at hi
        exact ⟨i, hi, hSi⟩
      | false =>
        rw [hSi] at hi
        simp only [Bool.false_eq_true, ite_false] at hi
        cases hi
    · rintro ⟨i, rfl, hSi⟩
      refine List.mem_filterMap.mpr ⟨i, List.mem_finRange i, ?_⟩
      rw [hSi]
      rfl
  have hmemB : ∀ v, v ∈ B ↔ ∃ i : Fin n, i.val = v ∧ S i = false := by
    intro v
    constructor
    · intro hv
      rcases List.mem_filterMap.mp hv with ⟨i, _, hi⟩
      cases hSi : S i with
      | true =>
        rw [hSi] at hi
        simp only [ite_true] at hi
        cases hi
      | false =>
        rw [hSi] at hi
        simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at hi
        exact ⟨i, hi, hSi⟩
    · rintro ⟨i, rfl, hSi⟩
      refine List.mem_filterMap.mpr ⟨i, List.mem_finRange i, ?_⟩
      rw [hSi]
      rfl
  have hdisj : ∀ v ∈ A, v ∉ B := by
    intro v hvA hvB
    rcases (hmemA v).mp hvA with ⟨i, hi, hSi⟩
    rcases (hmemB v).mp hvB with ⟨j, hj, hSj⟩
    have hij : i = j := Fin.ext (hi.trans hj.symm)
    rw [hij, hSj] at hSi
    exact Bool.noConfusion hSi
  rcases rado_extension_strong A B hdisj with ⟨b, hbA, hbB⟩
  refine ⟨b, fun i => ?_⟩
  cases hSi : S i with
  | true =>
    have hiA : i.val ∈ A := (hmemA i.val).mpr ⟨i, rfl, hSi⟩
    have hbi : radoEdge b i.val := (hbA i.val hiA).2
    exact ⟨fun _ => rfl, fun _ => (radoEdge_symm i.val b).mpr hbi⟩
  | false =>
    have hiB : i.val ∈ B := (hmemB i.val).mpr ⟨i, rfl, hSi⟩
    have hnbi : ¬ radoEdge b i.val := (hbB i.val hiB).2
    exact ⟨fun h => False.elim (hnbi ((radoEdge_symm i.val b).mp h)),
           fun h => Bool.noConfusion h⟩

private theorem indiscernible_disjoint (seq : Nat → Nat × Nat)
    (hind : IsPairIndiscernible seq) (hne0 : (seq 0).1 ≠ (seq 0).2) :
    ∀ i j, (seq i).1 ≠ (seq j).2 := by
  intro i j heq
  rcases Nat.lt_trichotomy i j with hij | rfl | hji
  · have hstep := (hind.1 i j i (j + 1) hij (Nat.lt_succ_of_lt hij)).2.2.1
    have heq2 : (seq i).1 = (seq (j + 1)).2 := hstep.mp heq
    have hbj : (seq j).2 = (seq (j + 1)).2 := heq.symm.trans heq2
    have hsame := (hind.1 j (j + 1) i j (Nat.lt_succ_self j) hij).2.1
    have hbij : (seq i).2 = (seq j).2 := hsame.mp hbj
    have hdiag : (seq i).1 = (seq i).2 := heq.trans hbij.symm
    exact hne0 ((hind.2 i 0).mp hdiag)
  · exact hne0 ((hind.2 i 0).mp heq)
  · have hstep := (hind.1 j i j (i + 1) hji (Nat.lt_succ_of_lt hji)).2.2.2
    have heq2 : (seq j).2 = (seq (i + 1)).1 := hstep.mp heq.symm
    have hai : (seq i).1 = (seq (i + 1)).1 := heq.trans heq2
    have hsame := (hind.1 i (i + 1) j i (Nat.lt_succ_self i) hji).1
    have haij : (seq j).1 = (seq i).1 := hsame.mp hai
    have hdiag : (seq j).1 = (seq j).2 := haij.trans heq
    exact hne0 ((hind.2 j 0).mp hdiag)

private theorem radoFormula_non_dividing (seq : Nat → Nat × Nat)
    (hind : IsPairIndiscernible seq) (hne0 : (seq 0).1 ≠ (seq 0).2) (I : List Nat) :
    ∃ x : Nat, ∀ i ∈ I, radoFormula x (seq i) := by
  let A : List Nat := I.map (fun i => (seq i).1)
  let B : List Nat := I.map (fun i => (seq i).2)
  have hdisj : ∀ a ∈ A, a ∉ B := by
    intro a haA haB
    rcases List.mem_map.mp haA with ⟨i, _, rfl⟩
    rcases List.mem_map.mp haB with ⟨j, _, hji⟩
    exact indiscernible_disjoint seq hind hne0 i j hji.symm
  rcases rado_extension_strong A B hdisj with ⟨x, hxA, hxB⟩
  refine ⟨x, fun i hi => ?_⟩
  exact ⟨(hxA (seq i).1 (List.mem_map.mpr ⟨i, hi, rfl⟩)).2,
         (hxB (seq i).2 (List.mem_map.mpr ⟨i, hi, rfl⟩)).2⟩

private theorem evalFormula2_swap (M : List Nat) (a b : Nat)
    (haM : a ∉ M) (hbM : b ∉ M)
    (hnbhd : ∀ m ∈ M, radoEdge a m ↔ radoEdge b m) :
    ∀ θ : GraphFormula2, paramsIn M θ → (evalFormula2 θ (a, b) ↔ evalFormula2 θ (b, a)) := by
  intro θ
  induction θ with
  | varEq =>
    intro _
    exact ⟨Eq.symm, Eq.symm⟩
  | varEdge =>
    intro _
    exact radoEdge_symm a b
  | eqParam1 m =>
    intro hm
    simp only [evalFormula2]
    exact ⟨fun h => False.elim (haM (h ▸ hm)), fun h => False.elim (hbM (h ▸ hm))⟩
  | eqParam2 m =>
    intro hm
    simp only [evalFormula2]
    exact ⟨fun h => False.elim (hbM (h ▸ hm)), fun h => False.elim (haM (h ▸ hm))⟩
  | edgeParam1 m =>
    intro hm
    exact hnbhd m hm
  | edgeParam2 m =>
    intro hm
    exact (hnbhd m hm).symm
  | not φ ih =>
    intro hφ
    have h := ih hφ
    exact ⟨fun hn h2 => hn (h.mpr h2), fun hn h1 => hn (h.mp h1)⟩
  | and φ ψ ihφ ihψ =>
    intro h
    have h1 := ihφ h.1
    have h2 := ihψ h.2
    exact ⟨fun ⟨p, q⟩ => ⟨h1.mp p, h2.mp q⟩, fun ⟨p, q⟩ => ⟨h1.mpr p, h2.mpr q⟩⟩
  | or φ ψ ihφ ihψ =>
    intro h
    have h1 := ihφ h.1
    have h2 := ihψ h.2
    exact ⟨fun hpq => hpq.elim (fun p => Or.inl (h1.mp p)) (fun q => Or.inr (h2.mp q)),
           fun hpq => hpq.elim (fun p => Or.inl (h1.mpr p)) (fun q => Or.inr (h2.mpr q))⟩

private theorem counterexample_definable_pq (M : List Nat) :
    ∃ d : Nat × Nat, d.1 ≠ d.2 ∧
      ∀ θ : GraphFormula2, paramsIn M θ → evalFormula2 θ d →
        ∃ d₁ d₂ : Nat × Nat, evalFormula2 θ d₁ ∧ evalFormula2 θ d₂ ∧
          ∀ x : Nat, ¬ (radoFormula x d₁ ∧ radoFormula x d₂) := by
  rcases rado_extension_strong [] M (fun _ h => False.elim (List.not_mem_nil h)) with ⟨a, _, haB⟩
  rcases rado_extension_strong [] (a :: M) (fun _ h => False.elim (List.not_mem_nil h)) with ⟨b, _, hbB⟩
  have hab : a ≠ b := Nat.ne_of_lt (hbB a List.mem_cons_self).1
  have haM : a ∉ M := fun h => Nat.lt_irrefl a (haB a h).1
  have hbM : b ∉ M := fun h => Nat.lt_irrefl b (hbB b (List.mem_cons_of_mem a h)).1
  have hnbhd : ∀ m ∈ M, radoEdge a m ↔ radoEdge b m := by
    intro m hm
    have hna : ¬ radoEdge a m := (haB m hm).2
    have hnb : ¬ radoEdge b m := (hbB m (List.mem_cons_of_mem a hm)).2
    exact ⟨fun h => False.elim (hna h), fun h => False.elim (hnb h)⟩
  refine ⟨(a, b), hab, fun θ hM hθ => ?_⟩
  have hθ' : evalFormula2 θ (b, a) := (evalFormula2_swap M a b haM hbM hnbhd θ hM).mp hθ
  refine ⟨(a, b), (b, a), hθ, hθ', fun x ⟨hf1, hf2⟩ => ?_⟩
  exact hf2.2 hf1.1

theorem OMA.solution : type_of% @OMA.S_mo_444961.main := by
  refine ⟨radoEdge_symm, radoEdge_irrefl, ?_, rado_shattering, radoFormula_non_dividing,
    counterexample_definable_pq⟩
  intro A B hdisj
  rcases rado_extension_strong A B hdisj with ⟨x, hxA, hxB⟩
  exact ⟨x, fun a ha => (hxA a ha).2, fun b hb => (hxB b hb).2⟩
