import OMAStatements.S_mo_339662

/-!
# Optimal substring questions in a one-lie guessing game

Formal verification of `OMA.S_mo_339662.main`:
1. Equivalence between bounded minimax (`win h S`), winning adaptive trees of height `≤ h`,
   `winningQuestion false`, and adversarial replies `respond`.
2. Equivalence between fixed-deadline exact-one-lie minimax (`exactWin h S`),
   `FixedDepth` trees satisfying `WinsBy true S T`, `winningQuestion true`, and replies.
3. Exact finite search `optimal n`, Hamming volume bound `(optimal n + 1) * n ≤ 2 ^ optimal n`,
   upper bound `optimal n ≤ 4 * n.log2 + 9` via lifting a `0`-lie infix-extension strategy
   with `liftTree`, and `exactOptimal n` properties.
4. Exact small values `optimal 3 = 5` and `optimal 4 = 5`.
-/

namespace OMA.P_mo_339662

open OMA.S_mo_339662

section Basics

private lemma mem_wordsThrough_iff : ∀ m : ℕ, ∀ w : Word, w ∈ wordsThrough m ↔ w.length ≤ m
  | 0, w => by
    simp [wordsThrough]
  | m + 1, w => by
    cases w with
    | nil =>
      simp [wordsThrough]
    | cons b t =>
      have ih := mem_wordsThrough_iff m t
      cases b <;> simp [wordsThrough, ih]

private lemma truth_eq_true_iff {n : ℕ} (q : Word) (k : Candidate n) :
    truth q k = true ↔ q <:+: binary k := by
  simp [truth]

private lemma truth_eq_false_iff {n : ℕ} (q : Word) (k : Candidate n) :
    truth q k = false ↔ ¬ (q <:+: binary k) := by
  simp [truth]

private lemma exists_equiv_query (n : ℕ) (q : Word) :
    ∃ q' ∈ queries n, ∀ k : Candidate n, truth q' k = truth q k := by
  by_cases h : ∃ k : Candidate n, truth q k = true
  · obtain ⟨k, hk⟩ := h
    have hinf : q <:+: binary k := (truth_eq_true_iff q k).mp hk
    have hlen : q.length ≤ (binary k).length := hinf.length_le
    have hlong : (binary k).length ≤ longest n :=
      Finset.le_sup (f := fun j : Candidate n => (binary j).length) (Finset.mem_univ k)
    refine ⟨q, (mem_wordsThrough_iff (longest n + 1) q).mpr (by omega), fun _ => rfl⟩
  · have h' : ∀ k : Candidate n, truth q k ≠ true := fun k hk => h ⟨k, hk⟩
    let q' : Word := List.replicate (longest n + 1) false
    have hq' : q' ∈ queries n :=
      (mem_wordsThrough_iff (longest n + 1) q').mpr (by simp [q'])
    refine ⟨q', hq', fun k => ?_⟩
    have hk_false : truth q k = false := Bool.eq_false_iff.mpr (h' k)
    rw [hk_false, truth_eq_false_iff]
    intro hinf
    have hlen : q'.length ≤ (binary k).length := hinf.length_le
    have hlong : (binary k).length ≤ longest n :=
      Finset.le_sup (f := fun j : Candidate n => (binary j).length) (Finset.mem_univ k)
    simp only [q', List.length_replicate] at hlen
    omega

private def listToNat : List Bool → ℕ
  | [] => 0
  | b :: t => Nat.bit b (listToNat t)

private lemma listToNat_bits : ∀ m : ℕ, listToNat m.bits = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      have hz : (0 : ℕ).bits = [] := by decide
      simp [listToNat, hz]
    · have hdiv_lt : m / 2 < m := Nat.div_lt_self (by omega) (by decide)
      by_cases heven : m % 2 = 0
      · have hm_pos_div : m / 2 ≠ 0 := by omega
        have hm_eq : m = Nat.bit false (m / 2) := by
          simp only [Nat.bit, cond_false]; omega
        rw [hm_eq, Nat.bits_append_bit _ _ (fun h => absurd h hm_pos_div)]
        simp only [listToNat]
        rw [ih (m / 2) hdiv_lt, ← hm_eq]
      · have hm_eq : m = Nat.bit true (m / 2) := by
          simp only [Nat.bit, cond_true]; omega
        rw [hm_eq, Nat.bits_append_bit _ _ (fun _ => rfl)]
        simp only [listToNat]
        rw [ih (m / 2) hdiv_lt, ← hm_eq]

private lemma binary_injective {n : ℕ} : Function.Injective (@binary n) := by
  intro k₁ k₂ h
  dsimp [binary] at h
  have hrev := congrArg List.reverse h
  simp only [List.reverse_reverse] at hrev
  have hval := congrArg listToNat hrev
  rw [listToNat_bits, listToNat_bits] at hval
  exact Fin.ext (by omega)

private lemma mem_bits_true_of_pos {m : ℕ} (hm : 0 < m) : true ∈ m.bits := by
  by_contra hno
  have hzero : ∀ b ∈ m.bits, b = false := by
    intro b hb
    cases b
    · rfl
    · exact absurd hb hno
  have hof : listToNat m.bits = 0 := by
    have gen : ∀ l : List Bool, (∀ b ∈ l, b = false) → listToNat l = 0 := by
      intro l hl
      induction l with
      | nil => simp [listToNat]
      | cons b t ih =>
        have hb : b = false := hl b (by simp)
        have ht : listToNat t = 0 := ih fun x hx => hl x (by simp [hx])
        simp [listToNat, hb, ht, Nat.bit]
    exact gen m.bits hzero
  rw [listToNat_bits] at hof
  omega

private lemma singleton_infix_of_mem {α : Type*} {a : α} : ∀ {l : List α}, a ∈ l → [a] <:+: l
  | [], h => by simp at h
  | x :: xs, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | hxs
    · exact ⟨[], xs, by simp⟩
    · obtain ⟨s, t, hst⟩ := singleton_infix_of_mem hxs
      exact ⟨x :: s, t, by simp [← hst]⟩

private lemma true_infix_binary {n : ℕ} (k : Candidate n) : [true] <:+: binary k := by
  have hm : true ∈ (binary k) := by
    dsimp [binary]
    rw [List.mem_reverse]
    exact mem_bits_true_of_pos (Nat.succ_pos _)
  exact singleton_infix_of_mem hm

private lemma bits_length_eq_log2_succ : ∀ m : ℕ, 0 < m → m.bits.length = m.log2 + 1 := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h1 : m = 1
    · rw [h1]; decide
    · have hm2 : 2 ≤ m := by omega
      have hdiv_pos : 0 < m / 2 := by omega
      have hdiv_lt : m / 2 < m := Nat.div_lt_self (by omega) (by decide)
      have ih_rec := ih (m / 2) hdiv_lt hdiv_pos
      have hbits : m.bits.length = (m / 2).bits.length + 1 := by
        by_cases heven : m % 2 = 0
        · have hm_pos_div : m / 2 ≠ 0 := by omega
          have hm_eq : m = Nat.bit false (m / 2) := by simp only [Nat.bit, cond_false]; omega
          rw [hm_eq, Nat.bits_append_bit _ _ (fun h => absurd h hm_pos_div), List.length_cons,
            ← hm_eq]
        · have hm_eq : m = Nat.bit true (m / 2) := by simp only [Nat.bit, cond_true]; omega
          rw [hm_eq, Nat.bits_append_bit _ _ (fun _ => rfl), List.length_cons, ← hm_eq]
      have hlog : m.log2 = (m / 2).log2 + 1 := by
        rw [Nat.log2_def, if_pos hm2]
      rw [hbits, ih_rec, hlog]

private lemma log2_mono {a b : ℕ} (hab : a ≤ b) : a.log2 ≤ b.log2 := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases ha2 : a < 2
    · rw [Nat.log2_def, if_neg (by omega : ¬ 2 ≤ a)]
      exact Nat.zero_le _
    · have ha2' : 2 ≤ a := by omega
      have hb2 : 2 ≤ b := by omega
      conv_lhs => rw [Nat.log2_def, if_pos ha2']
      conv_rhs => rw [Nat.log2_def, if_pos hb2]
      have hadiv : a / 2 < a := Nat.div_lt_self (by omega) (by decide)
      exact Nat.succ_le_succ (ih (a / 2) hadiv (Nat.div_le_div_right hab))

private lemma binary_length_le {n : ℕ} (k : Candidate n) : (binary k).length ≤ n.log2 + 1 := by
  dsimp [binary]
  rw [List.length_reverse, bits_length_eq_log2_succ _ (Nat.succ_pos _)]
  exact Nat.succ_le_succ (log2_mono k.isLt)

end Basics

section StateAndPlay

private lemma state_ext {n : ℕ} {S₁ S₂ : State n}
    (hf : ∀ k, k ∈ S₁.fresh ↔ k ∈ S₂.fresh)
    (hs : ∀ k, k ∈ S₁.spent ↔ k ∈ S₂.spent) : S₁ = S₂ := by
  cases S₁; cases S₂; congr 1 <;> ext k <;> [exact hf k; exact hs k]

private lemma card_filter_true_add_false {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Bool) :
    (s.filter (fun x => p x = true)).card + (s.filter (fun x => p x = false)).card = s.card := by
  have hdisj : Disjoint (s.filter (fun x => p x = true)) (s.filter (fun x => p x = false)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter] at hx1 hx2
    rw [hx1.2] at hx2
    cases hx2.2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  cases p x <;> simp

private lemma viable_step_subset {n : ℕ} (S : State n) (q : Word) (b : Bool) :
    viable (step S q b) ⊆ viable S := by
  intro k hk
  simp only [viable, step, Finset.mem_union, Finset.mem_filter] at hk ⊢
  tauto

private lemma mem_viable_iff {n : ℕ} (S : State n) (k : Candidate n) :
    k ∈ viable S ↔ possible S k 0 := by
  simp [viable, possible]

private lemma possible_step_iff {n : ℕ} (S : State n) (q : Word) (b : Bool)
    (k : Candidate n) (e : ℕ) :
    possible S k ((if truth q k = b then 0 else 1) + e) ↔ possible (step S q b) k e := by
  by_cases htb : truth q k = b
  · simp [possible, step, htb]
  · simp only [possible, step, Finset.mem_union, Finset.mem_filter, htb, ↓reduceIte]
    constructor
    · rintro (⟨hf, he⟩ | ⟨_, he⟩)
      · exact Or.inr ⟨Or.inr ⟨hf, htb⟩, by omega⟩
      · omega
    · rintro (⟨⟨_, hbad⟩, _⟩ | ⟨⟨_, hbad⟩ | ⟨hf, _⟩, he⟩)
      · exact False.elim hbad
      · exact False.elim hbad
      · exact Or.inl ⟨hf, by omega⟩

private lemma accepted_true_step_iff {n : ℕ} (S : State n) (q : Word) (b : Bool)
    (k : Candidate n) (e : ℕ) :
    accepted true S k ((if truth q k = b then 0 else 1) + e) ↔ accepted true (step S q b) k e := by
  by_cases htb : truth q k = b
  · simp [accepted, step, htb]
  · simp only [accepted, ↓reduceIte, step, Finset.mem_union, Finset.mem_filter, htb]
    constructor
    · rintro (⟨hf, he⟩ | ⟨_, he⟩)
      · exact Or.inr ⟨Or.inr ⟨hf, htb⟩, by omega⟩
      · omega
    · rintro (⟨⟨_, hbad⟩, _⟩ | ⟨⟨_, hbad⟩ | ⟨hf, _⟩, he⟩)
      · exact False.elim hbad
      · exact False.elim hbad
      · exact Or.inl ⟨hf, by omega⟩

private lemma accepted_true_imp_possible {n : ℕ} (S : State n) (k : Candidate n) (e : ℕ) :
    accepted true S k e → possible S k e := by
  simp only [accepted, ↓reduceIte, possible]
  rintro (⟨hf, rfl⟩ | ⟨hs, rfl⟩)
  · exact Or.inl ⟨hf, by omega⟩
  · exact Or.inr ⟨hs, rfl⟩

private lemma wins_imp_winsBy_true {n : ℕ} {S : State n} {T : Tree n} (hW : Wins S T) :
    WinsBy true S T := fun h a hplay k hacc =>
  hW h a hplay k (accepted_true_imp_possible S k (errors k h) hacc)

private lemma wins_leaf_iff {n : ℕ} (S : State n) :
    (∃ a : Option (Candidate n), Wins S (.leaf a)) ↔ (viable S).card ≤ 1 := by
  constructor
  · rintro ⟨a, ha⟩
    rw [Finset.card_le_one]
    intro k₁ hk₁ k₂ hk₂
    have h1 := ha [] a (.leaf a) k₁ ((mem_viable_iff S k₁).mp hk₁)
    have h2 := ha [] a (.leaf a) k₂ ((mem_viable_iff S k₂).mp hk₂)
    have heq : some k₁ = some k₂ := h1.symm.trans h2
    exact Option.some.inj heq
  · intro hcard
    by_cases hne : (viable S).Nonempty
    · refine ⟨some hne.choose, fun h a hp k hk => ?_⟩
      cases hp
      have hk_mem : k ∈ viable S := (mem_viable_iff S k).mpr hk
      have heq : k = hne.choose := (Finset.card_le_one.mp hcard) k hk_mem hne.choose hne.choose_spec
      simp [heq]
    · refine ⟨none, fun h a hp k hk => ?_⟩
      cases hp
      have hk_mem : k ∈ viable S := (mem_viable_iff S k).mpr hk
      exact absurd ⟨k, hk_mem⟩ hne

private lemma wins_ask_iff {n : ℕ} (S : State n) (q : Word) (y z : Tree n) :
    Wins S (.ask q y z) ↔ Wins (step S q true) y ∧ Wins (step S q false) z := by
  constructor
  · intro hW
    constructor
    · intro h a hp k hk
      exact hW ((q, true) :: h) a (.yes hp) k ((possible_step_iff S q true k (errors k h)).mpr hk)
    · intro h a hp k hk
      exact hW ((q, false) :: h) a (.no hp) k ((possible_step_iff S q false k (errors k h)).mpr hk)
  · rintro ⟨hy, hz⟩ h a hp k hk
    cases hp with
    | yes hp' =>
      exact hy _ a hp' k ((possible_step_iff S q true k _).mp hk)
    | no hp' =>
      exact hz _ a hp' k ((possible_step_iff S q false k _).mp hk)

private lemma wins_mono_viable {n : ℕ} {S₁ S₂ : State n} {T : Tree n}
    (hsub : S₁.fresh ⊆ S₂.fresh) (hsub' : S₁.spent ⊆ S₂.spent) (hW : Wins S₂ T) :
    Wins S₁ T := by
  intro h a hp k hk
  refine hW h a hp k ?_
  rcases hk with ⟨hf, he⟩ | ⟨hs, he⟩
  · exact Or.inl ⟨hsub hf, he⟩
  · exact Or.inr ⟨hsub' hs, he⟩

private lemma wins_step_eq_truth {n : ℕ} {S : State n} {q q' : Word}
    (heq : ∀ k : Candidate n, truth q' k = truth q k) (b : Bool) :
    step S q' b = step S q b := by
  simp only [step, heq]

private lemma winsBy_leaf_iff {n : ℕ} (S : State n) :
    (∃ a : Option (Candidate n), WinsBy true S (.leaf a)) ↔ S.spent.card ≤ 1 := by
  constructor
  · rintro ⟨a, ha⟩
    rw [Finset.card_le_one]
    intro k₁ hk₁ k₂ hk₂
    have h1 := ha [] a (.leaf a) k₁ (Or.inr ⟨hk₁, rfl⟩)
    have h2 := ha [] a (.leaf a) k₂ (Or.inr ⟨hk₂, rfl⟩)
    exact Option.some.inj (h1.symm.trans h2)
  · intro hcard
    by_cases hne : S.spent.Nonempty
    · refine ⟨some hne.choose, fun h a hp k hk => ?_⟩
      cases hp
      rcases hk with ⟨_, h1⟩ | ⟨hs, _⟩
      · simp [errors] at h1
      · have heq : k = hne.choose := (Finset.card_le_one.mp hcard) k hs hne.choose hne.choose_spec
        simp [heq]
    · refine ⟨none, fun h a hp k hk => ?_⟩
      cases hp
      rcases hk with ⟨_, h1⟩ | ⟨hs, _⟩
      · simp [errors] at h1
      · exact absurd ⟨k, hs⟩ hne

private lemma winsBy_ask_iff {n : ℕ} (S : State n) (q : Word) (y z : Tree n) :
    WinsBy true S (.ask q y z) ↔ WinsBy true (step S q true) y ∧ WinsBy true (step S q false) z := by
  constructor
  · intro hW
    constructor
    · intro h a hp k hk
      exact hW ((q, true) :: h) a (.yes hp) k
        ((accepted_true_step_iff S q true k (errors k h)).mpr hk)
    · intro h a hp k hk
      exact hW ((q, false) :: h) a (.no hp) k
        ((accepted_true_step_iff S q false k (errors k h)).mpr hk)
  · rintro ⟨hy, hz⟩ h a hp k hk
    cases hp with
    | yes hp' =>
      exact hy _ a hp' k ((accepted_true_step_iff S q true k _).mp hk)
    | no hp' =>
      exact hz _ a hp' k ((accepted_true_step_iff S q false k _).mp hk)

private lemma win_of_card_le_one {n : ℕ} :
    ∀ (h : ℕ) (S : State n), (viable S).card ≤ 1 → win h S = true
  | 0, S, hc => by simp [win, hc]
  | _ + 1, S, hc => by simp [win, hc]

private lemma win_iff_tree_exists {n : ℕ} :
    ∀ (h : ℕ) (S : State n), win h S = true ↔ ∃ T : Tree n, T.height ≤ h ∧ Wins S T
  | 0, S => by
    constructor
    · intro hw
      have hc : (viable S).card ≤ 1 := by simpa [win] using hw
      obtain ⟨a, ha⟩ := (wins_leaf_iff S).mpr hc
      exact ⟨.leaf a, by simp [Tree.height], ha⟩
    · rintro ⟨T, hT, hW⟩
      cases T with
      | leaf a =>
        exact (by simpa [win] using (wins_leaf_iff S).mp ⟨a, hW⟩)
      | ask q y z =>
        simp [Tree.height] at hT
  | h + 1, S => by
    have ih := @win_iff_tree_exists n h
    constructor
    · intro hw
      by_cases hc : (viable S).card ≤ 1
      · obtain ⟨a, ha⟩ := (wins_leaf_iff S).mpr hc
        exact ⟨.leaf a, by simp [Tree.height], ha⟩
      · have hq : ∃ q ∈ queries n, win h (step S q true) = true ∧ win h (step S q false) = true := by
          simpa [win, hc] using hw
        obtain ⟨q, _, hyt, hzt⟩ := hq
        obtain ⟨y, hyh, hyw⟩ := (ih (step S q true)).mp hyt
        obtain ⟨z, hzh, hzw⟩ := (ih (step S q false)).mp hzt
        refine ⟨.ask q y z, ?_, (wins_ask_iff S q y z).mpr ⟨hyw, hzw⟩⟩
        simp [Tree.height]
        omega
    · rintro ⟨T, hT, hW⟩
      cases T with
      | leaf a =>
        exact win_of_card_le_one (h + 1) S ((wins_leaf_iff S).mp ⟨a, hW⟩)
      | ask q y z =>
        simp only [Tree.height] at hT
        have hyh : y.height ≤ h := by omega
        have hzh : z.height ≤ h := by omega
        obtain ⟨hyw, hzw⟩ := (wins_ask_iff S q y z).mp hW
        obtain ⟨q', hq'm, hq'e⟩ := exists_equiv_query n q
        have hyw' : Wins (step S q' true) y := by
          rwa [wins_step_eq_truth hq'e]
        have hzw' : Wins (step S q' false) z := by
          rwa [wins_step_eq_truth hq'e]
        have hyt := (ih (step S q' true)).mpr ⟨y, hyh, hyw'⟩
        have hzt := (ih (step S q' false)).mpr ⟨z, hzh, hzw'⟩
        simp only [win, Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inr ⟨q', hq'm, hyt, hzt⟩

private lemma win_mono {n : ℕ} {h₁ h₂ : ℕ} {S : State n} (hle : h₁ ≤ h₂)
    (hw : win h₁ S = true) : win h₂ S = true := by
  obtain ⟨T, hT, hW⟩ := (win_iff_tree_exists h₁ S).mp hw
  exact (win_iff_tree_exists h₂ S).mpr ⟨T, hT.trans hle, hW⟩

private lemma winningQuestion_false_spec {n h : ℕ} {S : State n}
    (hc : 1 < (viable S).card) (hw : win (h + 1) S = true) :
    ∃ q, winningQuestion false h S = some q ∧ ∀ b, win h (step S q b) = true := by
  have hc_not : ¬ (viable S).card ≤ 1 := by omega
  have hex : ∃ q ∈ queries n, win h (step S q true) = true ∧ win h (step S q false) = true := by
    simpa [win, hc_not] using hw
  obtain ⟨q₀, hq₀m, hq₀t, hq₀f⟩ := hex
  let qs := (queries n).filter (fun q => win h (step S q true) = true ∧ win h (step S q false) = true)
  have hne : qs.Nonempty := ⟨q₀, Finset.mem_filter.mpr ⟨hq₀m, hq₀t, hq₀f⟩⟩
  refine ⟨qs.min' hne, ?_, fun b => ?_⟩
  · simp [winningQuestion, qs, hne]
  · have hmem := Finset.mem_filter.mp (Finset.min'_mem qs hne)
    cases b
    · exact hmem.2.2
    · exact hmem.2.1

private lemma respond_spec {n h : ℕ} {S : State n} (q : Word) (hw : win (h + 1) S = false) :
    let child := step S q (respond h S q)
    win h child = false ∧ 1 < (viable child).card := by
  obtain ⟨q', hq'm, hq'e⟩ := exists_equiv_query n q
  have hstep_eq : ∀ b, step S q' b = step S q b := fun b => wins_step_eq_truth hq'e b
  have hnot : ¬ (win h (step S q true) = true ∧ win h (step S q false) = true) := by
    intro ⟨ht, hf⟩
    have hwin' : win (h + 1) S = true := by
      simp only [win, Bool.or_eq_true, decide_eq_true_eq]
      refine Or.inr ⟨q', hq'm, ?_, ?_⟩ <;> rwa [hstep_eq]
    rw [hw] at hwin'
    exact Bool.false_ne_true hwin'
  have hchild_false : win h (step S q (respond h S q)) = false := by
    dsimp [respond]
    cases ht : win h (step S q true) with
    | false =>
      simp [ht]
    | true =>
      have hff : win h (step S q false) = false := by
        cases hf : win h (step S q false) with
        | false => rfl
        | true => exact absurd ⟨ht, hf⟩ hnot
      simp [hff]
  refine ⟨hchild_false, ?_⟩
  by_contra hcard
  have hle1 : (viable (step S q (respond h S q))).card ≤ 1 := by omega
  have hwt := win_of_card_le_one h _ hle1
  rw [hchild_false] at hwt
  exact Bool.false_ne_true hwt

private lemma exactWin_of_card_le_one {n : ℕ} :
    ∀ (h : ℕ) (S : State n), (viable S).card ≤ 1 → exactWin h S = true
  | 0, S, hc => by
    simp only [exactWin, decide_eq_true_eq]
    exact (Finset.card_le_card Finset.subset_union_right).trans hc
  | h + 1, S, hc => by
    simp only [exactWin, decide_eq_true_eq]
    have hnil : ([] : Word) ∈ queries n := (mem_wordsThrough_iff _ []).mpr (Nat.zero_le _)
    refine ⟨[], hnil, ?_, ?_⟩
    · exact exactWin_of_card_le_one h _ ((Finset.card_le_card (viable_step_subset S [] true)).trans hc)
    · exact exactWin_of_card_le_one h _ ((Finset.card_le_card (viable_step_subset S [] false)).trans hc)

private lemma exactWin_iff_tree_exists {n : ℕ} :
    ∀ (h : ℕ) (S : State n), exactWin h S = true ↔ ∃ T : Tree n, FixedDepth T h ∧ WinsBy true S T
  | 0, S => by
    constructor
    · intro hw
      have hc : S.spent.card ≤ 1 := by simpa [exactWin] using hw
      obtain ⟨a, ha⟩ := (winsBy_leaf_iff S).mpr hc
      exact ⟨.leaf a, trivial, ha⟩
    · rintro ⟨T, hT, hW⟩
      cases T with
      | leaf a => exact (by simpa [exactWin] using (winsBy_leaf_iff S).mp ⟨a, hW⟩)
      | ask q y z => exact False.elim hT
  | h + 1, S => by
    have ih := @exactWin_iff_tree_exists n h
    constructor
    · intro hw
      have hq : ∃ q ∈ queries n, exactWin h (step S q true) = true ∧
          exactWin h (step S q false) = true := by
        simpa [exactWin] using hw
      obtain ⟨q, _, hyt, hzt⟩ := hq
      obtain ⟨y, hyh, hyw⟩ := (ih (step S q true)).mp hyt
      obtain ⟨z, hzh, hzw⟩ := (ih (step S q false)).mp hzt
      exact ⟨.ask q y z, ⟨hyh, hzh⟩, (winsBy_ask_iff S q y z).mpr ⟨hyw, hzw⟩⟩
    · rintro ⟨T, hT, hW⟩
      cases T with
      | leaf a => exact False.elim hT
      | ask q y z =>
        rcases hT with ⟨hyh, hzh⟩
        obtain ⟨hyw, hzw⟩ := (winsBy_ask_iff S q y z).mp hW
        obtain ⟨q', hq'm, hq'e⟩ := exists_equiv_query n q
        have hyw' : WinsBy true (step S q' true) y := by rwa [wins_step_eq_truth hq'e]
        have hzw' : WinsBy true (step S q' false) z := by rwa [wins_step_eq_truth hq'e]
        have hyt := (ih (step S q' true)).mpr ⟨y, hyh, hyw'⟩
        have hzt := (ih (step S q' false)).mpr ⟨z, hzh, hzw'⟩
        simp only [exactWin, decide_eq_true_eq]
        exact ⟨q', hq'm, hyt, hzt⟩

private lemma winningQuestion_true_spec {n h : ℕ} {S : State n}
    (hw : exactWin (h + 1) S = true) :
    ∃ q, winningQuestion true h S = some q ∧ ∀ b, exactWin h (step S q b) = true := by
  have hex : ∃ q ∈ queries n, exactWin h (step S q true) = true ∧
      exactWin h (step S q false) = true := by
    simpa [exactWin] using hw
  obtain ⟨q₀, hq₀m, hq₀t, hq₀f⟩ := hex
  let qs := (queries n).filter (fun q => exactWin h (step S q true) = true ∧
      exactWin h (step S q false) = true)
  have hne : qs.Nonempty := ⟨q₀, Finset.mem_filter.mpr ⟨hq₀m, hq₀t, hq₀f⟩⟩
  refine ⟨qs.min' hne, ?_, fun b => ?_⟩
  · simp [winningQuestion, qs, hne]
  · have hmem := Finset.mem_filter.mp (Finset.min'_mem qs hne)
    cases b
    · exact hmem.2.2
    · exact hmem.2.1

private lemma exactRespond_spec {n h : ℕ} {S : State n} (q : Word) (hw : exactWin (h + 1) S = false) :
    let child := step S q (!(exactWin h (step S q true)))
    exactWin h child = false ∧ 1 < (viable child).card := by
  obtain ⟨q', hq'm, hq'e⟩ := exists_equiv_query n q
  have hstep_eq : ∀ b, step S q' b = step S q b := fun b => wins_step_eq_truth hq'e b
  have hnot : ¬ (exactWin h (step S q true) = true ∧ exactWin h (step S q false) = true) := by
    intro ⟨ht, hf⟩
    have hwin' : exactWin (h + 1) S = true := by
      simp only [exactWin, decide_eq_true_eq]
      refine ⟨q', hq'm, ?_, ?_⟩ <;> rwa [hstep_eq]
    rw [hw] at hwin'
    exact Bool.false_ne_true hwin'
  have hchild_false : exactWin h (step S q (!(exactWin h (step S q true)))) = false := by
    cases ht : exactWin h (step S q true) with
    | false =>
      simp [ht]
    | true =>
      have hff : exactWin h (step S q false) = false := by
        cases hf : exactWin h (step S q false) with
        | false => rfl
        | true => exact absurd ⟨ht, hf⟩ hnot
      simp [hff]
  refine ⟨hchild_false, ?_⟩
  by_contra hcard
  have hle1 : (viable (step S q (!(exactWin h (step S q true))))).card ≤ 1 := by omega
  have hwt := exactWin_of_card_le_one h _ hle1
  rw [hchild_false] at hwt
  exact Bool.false_ne_true hwt

end StateAndPlay

section PaddingAndCapacity

private def padTree {n : ℕ} : ℕ → Tree n → Tree n
  | 0, .leaf a => .leaf a
  | 0, .ask _ _ _ => .leaf none
  | h + 1, .leaf a => .ask [] (padTree h (.leaf a)) (padTree h (.leaf a))
  | h + 1, .ask q y z => .ask q (padTree h y) (padTree h z)

private lemma padTree_fixedDepth {n : ℕ} :
    ∀ (h : ℕ) (T : Tree n), T.height ≤ h → FixedDepth (padTree h T) h
  | 0, .leaf _, _ => trivial
  | 0, .ask _ _ _, hT => by simp [Tree.height] at hT
  | h + 1, .leaf a, _ =>
    ⟨padTree_fixedDepth h (.leaf a) (Nat.zero_le _),
     padTree_fixedDepth h (.leaf a) (Nat.zero_le _)⟩
  | h + 1, .ask _ y z, hT => by
    simp only [Tree.height] at hT
    exact ⟨padTree_fixedDepth h y (by omega), padTree_fixedDepth h z (by omega)⟩

private lemma wins_leaf_step {n : ℕ} {S : State n} {a : Option (Candidate n)}
    (q : Word) (b : Bool) (hW : Wins S (.leaf a)) : Wins (step S q b) (.leaf a) := by
  intro h a' hp k hk
  cases hp
  have hmem : k ∈ viable S := viable_step_subset S q b ((mem_viable_iff _ k).mpr hk)
  exact hW [] a (.leaf a) k ((mem_viable_iff S k).mp hmem)

private lemma padTree_wins {n : ℕ} :
    ∀ (h : ℕ) (S : State n) (T : Tree n), T.height ≤ h → Wins S T → Wins S (padTree h T)
  | 0, _, .leaf _, _, hW => hW
  | 0, _, .ask _ _ _, hT, _ => by simp [Tree.height] at hT
  | h + 1, S, .leaf a, _, hW => by
    rw [padTree, wins_ask_iff]
    exact ⟨padTree_wins h _ (.leaf a) (Nat.zero_le _) (wins_leaf_step [] true hW),
           padTree_wins h _ (.leaf a) (Nat.zero_le _) (wins_leaf_step [] false hW)⟩
  | h + 1, S, .ask q y z, hT, hW => by
    simp only [Tree.height] at hT
    rw [padTree, wins_ask_iff]
    obtain ⟨hyw, hzw⟩ := (wins_ask_iff S q y z).mp hW
    exact ⟨padTree_wins h _ y (by omega) hyw, padTree_wins h _ z (by omega) hzw⟩

private lemma exactWin_of_win {n h : ℕ} {S : State n} (hw : win h S = true) :
    exactWin h S = true := by
  obtain ⟨T, hT, hW⟩ := (win_iff_tree_exists h S).mp hw
  exact (exactWin_iff_tree_exists h S).mpr
    ⟨padTree h T, padTree_fixedDepth h T hT, wins_imp_winsBy_true (padTree_wins h S T hT hW)⟩

private lemma disjoint_step {n : ℕ} {S : State n} (q : Word) (b : Bool)
    (hd : Disjoint S.fresh S.spent) : Disjoint (step S q b).fresh (step S q b).spent := by
  rw [Finset.disjoint_left] at hd ⊢
  intro k hkf hks
  simp only [step, Finset.mem_union, Finset.mem_filter] at hkf hks
  rcases hks with ⟨hks, _⟩ | ⟨_, hbad⟩
  · exact hd hkf.1 hks
  · exact hbad hkf.2

private lemma pow_ge_succ (h : ℕ) : h + 1 ≤ 2 ^ h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ']
    omega

private lemma cap_le_pow {n : ℕ} :
    ∀ (h : ℕ) (S : State n) (T : Tree n),
      Disjoint S.fresh S.spent → T.height ≤ h → Wins S T →
      S.fresh.card * (h + 1) + S.spent.card ≤ 2 ^ h
  | h, S, .leaf a, hd, _, hW => by
    have hcard : (viable S).card ≤ 1 := (wins_leaf_iff S).mp ⟨a, hW⟩
    have hunion : S.fresh.card + S.spent.card = (viable S).card := by
      simpa [viable] using (Finset.card_union_of_disjoint hd).symm
    have hsum : S.fresh.card + S.spent.card ≤ 1 := hunion ▸ hcard
    by_cases hf : S.fresh.card = 0
    · simp only [hf, Nat.zero_mul, Nat.zero_add]
      have h1 : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by decide)
      omega
    · have hf1 : S.fresh.card = 1 := by omega
      have hs0 : S.spent.card = 0 := by omega
      simp only [hf1, Nat.one_mul, hs0, Nat.add_zero]
      exact pow_ge_succ h
  | 0, _, .ask _ _ _, _, hT, _ => by
    simp [Tree.height] at hT
  | h + 1, S, .ask q y z, hd, hT, hW => by
    simp only [Tree.height] at hT
    obtain ⟨hyw, hzw⟩ := (wins_ask_iff S q y z).mp hW
    have ih1 := cap_le_pow h (step S q true) y (disjoint_step q true hd) (by omega) hyw
    have ih2 := cap_le_pow h (step S q false) z (disjoint_step q false hd) (by omega) hzw
    have hf_split : (step S q true).fresh.card + (step S q false).fresh.card = S.fresh.card := by
      simp only [step]
      exact card_filter_true_add_false S.fresh (fun k => truth q k)
    have hsp_true : (step S q true).spent.card =
        (S.spent.filter (fun k => truth q k = true)).card +
        (S.fresh.filter (fun k => truth q k = false)).card := by
      have hsub : (S.fresh.filter (fun k => truth q k ≠ true)) =
          S.fresh.filter (fun k => truth q k = false) := by
        apply Finset.filter_congr
        intro k _
        simp only [ne_eq, Bool.not_eq_true]
      rw [← hsub]
      apply Finset.card_union_of_disjoint
      rw [Finset.disjoint_left] at hd ⊢
      intro k hk1 hk2
      simp only [Finset.mem_filter] at hk1 hk2
      exact hd hk2.1 hk1.1
    have hsp_false : (step S q false).spent.card =
        (S.spent.filter (fun k => truth q k = false)).card +
        (S.fresh.filter (fun k => truth q k = true)).card := by
      have hsub : (S.fresh.filter (fun k => truth q k ≠ false)) =
          S.fresh.filter (fun k => truth q k = true) := by
        apply Finset.filter_congr
        intro k _
        simp only [ne_eq, Bool.not_eq_false]
      rw [← hsub]
      apply Finset.card_union_of_disjoint
      rw [Finset.disjoint_left] at hd ⊢
      intro k hk1 hk2
      simp only [Finset.mem_filter] at hk1 hk2
      exact hd hk2.1 hk1.1
    have hsp_split :
        (S.spent.filter (fun k => truth q k = true)).card +
        (S.spent.filter (fun k => truth q k = false)).card = S.spent.card :=
      card_filter_true_add_false S.spent (fun k => truth q k)
    have hfr_split :
        (S.fresh.filter (fun k => truth q k = false)).card +
        (S.fresh.filter (fun k => truth q k = true)).card = S.fresh.card := by
      rw [Nat.add_comm]
      exact card_filter_true_add_false S.fresh (fun k => truth q k)
    have hsum_eq :
        S.fresh.card * (h + 2) + S.spent.card =
        ((step S q true).fresh.card * (h + 1) + (step S q true).spent.card) +
        ((step S q false).fresh.card * (h + 1) + (step S q false).spent.card) := by
      rw [hsp_true, hsp_false]
      have hmul : (step S q true).fresh.card * (h + 1) + (step S q false).fresh.card * (h + 1) =
          S.fresh.card * (h + 1) := by
        rw [← Nat.add_mul, hf_split]
      have hfresh_mul : S.fresh.card * (h + 2) = S.fresh.card * (h + 1) + S.fresh.card :=
        calc S.fresh.card * (h + 2) = S.fresh.card * ((h + 1) + 1) := rfl
          _ = S.fresh.card * (h + 1) + S.fresh.card * 1 := Nat.mul_add _ _ _
          _ = S.fresh.card * (h + 1) + S.fresh.card := by rw [Nat.mul_one]
      omega
    rw [hsum_eq, Nat.pow_succ']
    omega

end PaddingAndCapacity

section FiniteLimitStrategy

private lemma exists_max_binary_length {n : ℕ} {A : Finset (Candidate n)} (hA : A.Nonempty) :
    ∃ k₀ ∈ A, ∀ k ∈ A, (binary k).length ≤ (binary k₀).length := by
  have him : (A.image (fun k => (binary k).length)).Nonempty := hA.image _
  obtain ⟨k₀, hk₀, hlen⟩ :=
    Finset.mem_image.mp (Finset.max'_mem (A.image (fun k => (binary k).length)) him)
  refine ⟨k₀, hk₀, fun k hk => ?_⟩
  rw [hlen]
  exact Finset.le_max' (A.image (fun k => (binary k).length)) (binary k).length
    (Finset.mem_image_of_mem _ hk)

private lemma truth_binary_max_iff {n : ℕ} {A : Finset (Candidate n)} {k₀ : Candidate n}
    (hmax : ∀ k ∈ A, (binary k).length ≤ (binary k₀).length)
    {k : Candidate n} (hk : k ∈ A) :
    truth (binary k₀) k = true ↔ k = k₀ := by
  rw [truth_eq_true_iff]
  constructor
  · intro hinf
    have hle1 : (binary k₀).length ≤ (binary k).length := hinf.length_le
    have hle2 : (binary k).length ≤ (binary k₀).length := hmax k hk
    have hlen : (binary k₀).length = (binary k).length := by omega
    rcases hinf with ⟨s, t, hst⟩
    have hst_len := congrArg List.length hst
    simp only [List.length_append] at hst_len
    have hs0 : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hs0; subst ht0
    simp only [List.nil_append, List.append_nil] at hst
    exact binary_injective hst.symm
  · rintro rfl
    exact List.infix_rfl

private noncomputable def spentWin {n : ℕ} (A : Finset (Candidate n)) : Tree n :=
  if hcard : A.card ≤ 1 then
    .leaf (if hne : A.Nonempty then some hne.choose else none)
  else
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    let k₀ := Classical.choose (exists_max_binary_length hne)
    .ask (binary k₀) (.leaf (some k₀)) (spentWin (A.erase k₀))
termination_by A.card
decreasing_by
  have hspec := Classical.choose_spec (exists_max_binary_length hne)
  exact Finset.card_erase_lt_of_mem hspec.1

private lemma spentWin_height {n : ℕ} (A : Finset (Candidate n)) :
    (spentWin A).height ≤ A.card - 1 := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | h m ih =>
    subst hn
    by_cases hcard : A.card ≤ 1
    · rw [spentWin, dif_pos hcard]
      simp [Tree.height]
    · rw [spentWin, dif_neg hcard]
      have hne : A.Nonempty := Finset.card_pos.mp (by omega)
      have hk₀ := (Classical.choose_spec (exists_max_binary_length hne)).1
      have her_card : (A.erase (Classical.choose (exists_max_binary_length hne))).card = A.card - 1 :=
        Finset.card_erase_of_mem hk₀
      have her_lt : (A.erase (Classical.choose (exists_max_binary_length hne))).card < A.card :=
        Finset.card_erase_lt_of_mem hk₀
      have ih_rec := ih _ her_lt _ rfl
      dsimp only
      simp only [Tree.height]
      omega

private lemma spentWin_wins {n : ℕ} (A : Finset (Candidate n)) :
    Wins ⟨∅, A⟩ (spentWin A) := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | h m ih =>
    subst hn
    by_cases hcard : A.card ≤ 1
    · rw [spentWin, dif_pos hcard]
      intro h a hp k hk
      cases hp
      by_cases hne : A.Nonempty
      · rw [dif_pos hne]
        have hkA : k ∈ A := by
          rcases hk with ⟨hf, _⟩ | ⟨hs, _⟩
          · simp at hf
          · exact hs
        have heq_k : k = hne.choose := (Finset.card_le_one.mp hcard) k hkA hne.choose hne.choose_spec
        simp [heq_k]
      · rw [dif_neg hne]
        rcases hk with ⟨hf, _⟩ | ⟨hs, _⟩
        · simp at hf
        · exact absurd ⟨k, hs⟩ hne
    · rw [spentWin, dif_neg hcard]
      have hne : A.Nonempty := Finset.card_pos.mp (by omega)
      have hspec := Classical.choose_spec (exists_max_binary_length hne)
      have hk₀ := hspec.1
      have hmax := hspec.2
      dsimp only
      rw [wins_ask_iff]
      constructor
      · have hstep_T : step (⟨∅, A⟩ : State n)
            (binary (Classical.choose (exists_max_binary_length hne))) true =
            ⟨∅, {Classical.choose (exists_max_binary_length hne)}⟩ := by
          apply state_ext <;> intro k
          · simp [step]
          · simp only [step, Finset.filter_empty, Finset.union_empty, Finset.mem_filter,
              Finset.mem_singleton]
            constructor
            · rintro ⟨hk, htb⟩
              exact (truth_binary_max_iff hmax hk).mp htb
            · rintro rfl
              exact ⟨hk₀, (truth_binary_max_iff hmax hk₀).mpr rfl⟩
        rw [hstep_T]
        intro h a hp k hk
        cases hp
        rcases hk with ⟨hf, _⟩ | ⟨hs, _⟩
        · simp at hf
        · simp only [Finset.mem_singleton] at hs
          simp [hs]
      · have hstep_F : step (⟨∅, A⟩ : State n)
            (binary (Classical.choose (exists_max_binary_length hne))) false =
            ⟨∅, A.erase (Classical.choose (exists_max_binary_length hne))⟩ := by
          apply state_ext <;> intro k
          · simp [step]
          · simp only [step, Finset.filter_empty, Finset.union_empty, Finset.mem_filter,
              Finset.mem_erase]
            constructor
            · rintro ⟨hk, htb⟩
              refine ⟨fun hne => ?_, hk⟩
              subst hne
              have ht := (truth_binary_max_iff hmax hk₀).mpr rfl
              rw [ht] at htb
              cases htb
            · rintro ⟨hne_k, hk⟩
              refine ⟨hk, Bool.eq_false_iff.mpr fun ht => ?_⟩
              exact hne_k ((truth_binary_max_iff hmax hk).mp ht)
        rw [hstep_F]
        exact ih _ (Finset.card_erase_lt_of_mem hk₀) _ rfl

private lemma step_binary_fresh {n : ℕ} {S : State n} {k₀ : Candidate n}
    (hd : Disjoint S.fresh S.spent)
    (hk₀ : k₀ ∈ S.fresh)
    (hmax : ∀ k ∈ viable S, (binary k).length ≤ (binary k₀).length) :
    step (step S (binary k₀) true) (binary k₀) true = ⟨{k₀}, ∅⟩ ∧
    step (step S (binary k₀) true) (binary k₀) false = ⟨∅, S.fresh⟩ ∧
    step (step S (binary k₀) false) (binary k₀) true = ⟨∅, S.fresh⟩ ∧
    step (step S (binary k₀) false) (binary k₀) false = ⟨S.fresh.erase k₀, S.spent⟩ := by
  have hk₀_not_sp : k₀ ∉ S.spent := (Finset.disjoint_left.mp hd) hk₀
  have hiff_fr : ∀ k ∈ S.fresh, truth (binary k₀) k = true ↔ k = k₀ := fun k hk =>
    truth_binary_max_iff hmax (Finset.mem_union_left _ hk)
  have hfalse_sp : ∀ k ∈ S.spent, truth (binary k₀) k = false := by
    intro k hk
    refine Bool.eq_false_iff.mpr fun ht => ?_
    have heq := (truth_binary_max_iff hmax (Finset.mem_union_right _ hk)).mp ht
    subst heq
    exact hk₀_not_sp hk
  have h1 : step (step S (binary k₀) true) (binary k₀) true = ⟨{k₀}, ∅⟩ := by
    apply state_ext <;> intro k
    · simp only [step, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hkf, _⟩, ht⟩
        exact (hiff_fr k hkf).mp ht
      · intro hkk
        rw [hkk]
        have ht := (hiff_fr k₀ hk₀).mpr rfl
        exact ⟨⟨hk₀, ht⟩, ht⟩
    · simp only [step, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨⟨hks, ht⟩ | ⟨_, hne⟩, ht2⟩ | ⟨⟨_, ht1⟩, hne⟩)
        · have hkf := hfalse_sp k hks; rw [hkf] at ht; cases ht
        · exact absurd ht2 hne
        · exact absurd ht1 hne
      · simp
  have h2 : step (step S (binary k₀) true) (binary k₀) false = ⟨∅, S.fresh⟩ := by
    apply state_ext <;> intro k
    · simp only [step, Finset.mem_filter]
      constructor
      · rintro ⟨⟨_, ht⟩, hf⟩
        rw [ht] at hf; cases hf
      · simp
    · simp only [step, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨⟨hks, ht⟩ | ⟨hkf, _⟩, hf⟩ | ⟨⟨hkf, _⟩, _⟩)
        · have hkf := hfalse_sp k hks; rw [hkf] at ht; cases ht
        · exact hkf
        · exact hkf
      · intro hkf
        by_cases htb : truth (binary k₀) k = true
        · exact Or.inr ⟨⟨hkf, htb⟩, by simp [htb]⟩
        · have hfb : truth (binary k₀) k = false := Bool.eq_false_iff.mpr htb
          exact Or.inl ⟨Or.inr ⟨hkf, htb⟩, hfb⟩
  have h3 : step (step S (binary k₀) false) (binary k₀) true = ⟨∅, S.fresh⟩ := by
    apply state_ext <;> intro k
    · simp only [step, Finset.mem_filter]
      constructor
      · rintro ⟨⟨_, hf⟩, ht⟩
        rw [ht] at hf; cases hf
      · simp
    · simp only [step, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨⟨hks, hf⟩ | ⟨hkf, _⟩, ht⟩ | ⟨⟨hkf, _⟩, _⟩)
        · have hkf := hfalse_sp k hks; rw [hkf] at ht; cases ht
        · exact hkf
        · exact hkf
      · intro hkf
        by_cases htb : truth (binary k₀) k = true
        · exact Or.inl ⟨Or.inr ⟨hkf, by simp [htb]⟩, htb⟩
        · have hfb : truth (binary k₀) k = false := Bool.eq_false_iff.mpr htb
          exact Or.inr ⟨⟨hkf, hfb⟩, by simp [hfb]⟩
  have h4 : step (step S (binary k₀) false) (binary k₀) false = ⟨S.fresh.erase k₀, S.spent⟩ := by
    apply state_ext <;> intro k
    · simp only [step, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hkf, hf⟩, _⟩
        refine ⟨fun hne => ?_, hkf⟩
        have ht := (hiff_fr k₀ hk₀).mpr rfl
        rw [hne, ht] at hf; cases hf
      · rintro ⟨hne, hkf⟩
        have hfb : truth (binary k₀) k = false := Bool.eq_false_iff.mpr fun ht =>
          hne ((hiff_fr k hkf).mp ht)
        exact ⟨⟨hkf, hfb⟩, hfb⟩
    · simp only [step, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨⟨hks, _⟩ | ⟨hkf, hnf⟩, hf⟩ | ⟨⟨_, hf⟩, hnf⟩)
        · exact hks
        · exact absurd hf hnf
        · exact absurd hf hnf
      · intro hks
        exact Or.inl ⟨Or.inl ⟨hks, hfalse_sp k hks⟩, hfalse_sp k hks⟩
  exact ⟨h1, h2, h3, h4⟩

private lemma step_binary_spent {n : ℕ} {S : State n} {k₀ : Candidate n}
    (hd : Disjoint S.fresh S.spent)
    (hk₀ : k₀ ∈ S.spent)
    (hmax : ∀ k ∈ viable S, (binary k).length ≤ (binary k₀).length) :
    step S (binary k₀) true = ⟨∅, insert k₀ S.fresh⟩ ∧
    step S (binary k₀) false = ⟨S.fresh, S.spent.erase k₀⟩ := by
  have hk₀_not_fr : k₀ ∉ S.fresh := (Finset.disjoint_right.mp hd) hk₀
  have hfalse_fr : ∀ k ∈ S.fresh, truth (binary k₀) k = false := by
    intro k hk
    refine Bool.eq_false_iff.mpr fun ht => ?_
    have heq := (truth_binary_max_iff hmax (Finset.mem_union_left _ hk)).mp ht
    subst heq
    exact hk₀_not_fr hk
  have hiff_sp : ∀ k ∈ S.spent, truth (binary k₀) k = true ↔ k = k₀ := fun k hk =>
    truth_binary_max_iff hmax (Finset.mem_union_right _ hk)
  have h1 : step S (binary k₀) true = ⟨∅, insert k₀ S.fresh⟩ := by
    apply state_ext <;> intro k
    · simp only [step, Finset.mem_filter]
      constructor
      · rintro ⟨hkf, ht⟩
        have hf := hfalse_fr k hkf
        rw [hf] at ht; cases ht
      · simp
    · simp only [step, Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro (⟨hks, ht⟩ | ⟨hkf, _⟩)
        · exact Or.inl ((hiff_sp k hks).mp ht)
        · exact Or.inr hkf
      · rintro (hkk | hkf)
        · rw [hkk]; exact Or.inl ⟨hk₀, (hiff_sp k₀ hk₀).mpr rfl⟩
        · exact Or.inr ⟨hkf, by simp [hfalse_fr k hkf]⟩
  have h2 : step S (binary k₀) false = ⟨S.fresh, S.spent.erase k₀⟩ := by
    apply state_ext <;> intro k
    · simp only [step, Finset.mem_filter]
      exact ⟨fun h => h.1, fun h => ⟨h, hfalse_fr k h⟩⟩
    · simp only [step, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro (⟨hks, hf⟩ | ⟨hkf, hnf⟩)
        · refine ⟨fun hne => ?_, hks⟩
          have ht := (hiff_sp k₀ hk₀).mpr rfl
          rw [hne, ht] at hf; cases hf
        · exact absurd (hfalse_fr k hkf) hnf
      · rintro ⟨hne, hks⟩
        exact Or.inl ⟨hks, Bool.eq_false_iff.mpr fun ht => hne ((hiff_sp k hks).mp ht)⟩
  exact ⟨h1, h2⟩

private lemma exists_tree_budget {n : ℕ} (S : State n) (hd : Disjoint S.fresh S.spent) :
    ∃ T : Tree n,
      T.height ≤ (if S.fresh.Nonempty then 2 * S.fresh.card + S.spent.card - 1 else S.spent.card - 1) ∧
      Wins S T := by
  by_cases hcard : (viable S).card ≤ 1
  · obtain ⟨a, ha⟩ := (wins_leaf_iff S).mpr hcard
    exact ⟨.leaf a, Nat.zero_le _, ha⟩
  · by_cases hf_ne : S.fresh.Nonempty
    · have hvi_ne : (viable S).Nonempty := ⟨hf_ne.choose, Finset.mem_union_left _ hf_ne.choose_spec⟩
      obtain ⟨k₀, hk₀_vi, hmax⟩ := exists_max_binary_length hvi_ne
      rcases Finset.mem_union.mp hk₀_vi with hk₀_fr | hk₀_sp
      · obtain ⟨hYY, hYN, hNY, hNN⟩ := step_binary_fresh hd hk₀_fr hmax
        have hm_NN : 2 * (S.fresh.erase k₀).card + S.spent.card < 2 * S.fresh.card + S.spent.card := by
          have := Finset.card_erase_lt_of_mem hk₀_fr
          omega
        obtain ⟨T_NN, hT_NN_h, hT_NN_w⟩ :=
          exists_tree_budget ⟨S.fresh.erase k₀, S.spent⟩
            (Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hd)
        let T_Y : Tree n := .ask (binary k₀) (.leaf (some k₀)) (spentWin S.fresh)
        let T_N : Tree n := .ask (binary k₀) (spentWin S.fresh) T_NN
        let T : Tree n := .ask (binary k₀) T_Y T_N
        refine ⟨T, ?_, ?_⟩
        · simp only [hf_ne, ↓reduceIte]
          have hsw := spentWin_height S.fresh
          have hf_pos : 1 ≤ S.fresh.card := hf_ne.card_pos
          have hsum_ge : 2 ≤ S.fresh.card + S.spent.card := by
            have hu : (viable S).card = S.fresh.card + S.spent.card :=
              Finset.card_union_of_disjoint hd
            omega
          have hT_NN_bound : T_NN.height ≤ 2 * S.fresh.card + S.spent.card - 3 := by
            by_cases hf2 : (S.fresh.erase k₀).Nonempty
            · have hc := Finset.card_erase_of_mem hk₀_fr
              simp only [hf2, ↓reduceIte, hc] at hT_NN_h
              omega
            · have hf0 : (S.fresh.erase k₀).card = 0 :=
                Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hf2)
              have hfc := Finset.card_erase_of_mem hk₀_fr
              have hf1 : S.fresh.card = 1 := by omega
              simp only [hf2, ↓reduceIte] at hT_NN_h
              omega
          simp only [T, T_Y, T_N, Tree.height]
          omega
        · rw [wins_ask_iff]
          constructor
          · rw [wins_ask_iff, hYY, hYN]
            refine ⟨?_, spentWin_wins S.fresh⟩
            intro h a hp k hk
            cases hp
            rcases hk with ⟨hf, _⟩ | ⟨hs, _⟩
            · simp only [Finset.mem_singleton] at hf; simp [hf]
            · simp at hs
          · rw [wins_ask_iff, hNY, hNN]
            exact ⟨spentWin_wins S.fresh, hT_NN_w⟩
      · obtain ⟨hT, hF⟩ := step_binary_spent hd hk₀_sp hmax
        have hm_F : 2 * S.fresh.card + (S.spent.erase k₀).card < 2 * S.fresh.card + S.spent.card := by
          have := Finset.card_erase_lt_of_mem hk₀_sp
          omega
        obtain ⟨T_F, hT_F_h, hT_F_w⟩ :=
          exists_tree_budget ⟨S.fresh, S.spent.erase k₀⟩
            (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hd)
        refine ⟨.ask (binary k₀) (spentWin (insert k₀ S.fresh)) T_F, ?_, ?_⟩
        · simp only [hf_ne, ↓reduceIte]
          have hsw := spentWin_height (insert k₀ S.fresh)
          have hc_ins : (insert k₀ S.fresh).card ≤ S.fresh.card + 1 := Finset.card_insert_le _ _
          have hsp_ge : 1 ≤ S.spent.card :=
            (Finset.nonempty_of_ne_empty (Finset.ne_empty_of_mem hk₀_sp)).card_pos
          have hfr_ge : 1 ≤ S.fresh.card := hf_ne.card_pos
          have hsp_er := Finset.card_erase_of_mem hk₀_sp
          simp only [hf_ne, ↓reduceIte, hsp_er] at hT_F_h
          simp only [Tree.height]
          omega
        · rw [wins_ask_iff, hT, hF]
          exact ⟨spentWin_wins _, hT_F_w⟩
    · have hf_empty : S.fresh = ∅ := Finset.not_nonempty_iff_eq_empty.mp hf_ne
      have hS_eq : S = ⟨∅, S.spent⟩ := by
        cases S
        dsimp at hf_empty
        subst hf_empty
        rfl
      refine ⟨spentWin S.spent, ?_, ?_⟩
      · simp only [hf_ne, ↓reduceIte]
        exact spentWin_height S.spent
      · rw [hS_eq]
        exact spentWin_wins S.spent
termination_by 2 * S.fresh.card + S.spent.card

private lemma win_three_mul_pred (n : ℕ) : win (3 * (n - 1)) (initial n) = true := by
  by_cases hn2 : n < 2
  · have hcard : (viable (initial n)).card ≤ 1 := by
      simp only [viable, initial, Finset.union_empty, Finset.card_univ, Fintype.card_fin]
      omega
    exact win_of_card_le_one (3 * (n - 1)) (initial n) hcard
  · obtain ⟨T, hT, hW⟩ := exists_tree_budget (initial n) (by simp [initial])
    refine (win_iff_tree_exists _ _).mpr ⟨T, hT.trans ?_, hW⟩
    have hne : (initial n).fresh.Nonempty := by
      simp only [initial, Finset.univ_nonempty_iff]
      exact Fin.pos_iff_nonempty.mp (by omega)
    rw [if_pos hne]
    simp only [initial, Finset.card_univ, Fintype.card_fin, Finset.card_empty, Nat.add_zero]
    omega

end FiniteLimitStrategy

section LogarithmicBound

private def liftTree {n : ℕ} : Tree n → Tree n
  | .leaf a => .leaf a
  | .ask q y z =>
    .ask q
      (.ask q (liftTree y) (.ask q y z))
      (.ask q (.ask q y z) (liftTree z))

private lemma liftTree_height {n : ℕ} (T : Tree n) :
    (liftTree T).height ≤ 2 * T.height + 1 := by
  induction T with
  | leaf a => simp [liftTree, Tree.height]
  | ask q y z ihy ihz =>
    simp only [liftTree, Tree.height]
    omega

private lemma step_step_same_true {n : ℕ} (S : State n) (q : Word) :
    (step (step S q true) q true).fresh = S.fresh.filter (fun k => truth q k = true) ∧
    (step (step S q true) q true).spent = S.spent.filter (fun k => truth q k = true) := by
  constructor <;> ext k <;> by_cases htb : truth q k = true <;> simp [step, htb]

private lemma step_step_same_false {n : ℕ} (S : State n) (q : Word) :
    (step (step S q false) q false).fresh = S.fresh.filter (fun k => truth q k = false) ∧
    (step (step S q false) q false).spent = S.spent.filter (fun k => truth q k = false) := by
  constructor <;> ext k <;> by_cases htb : truth q k = true <;> simp [step, htb]

private lemma step_step_diff_tf {n : ℕ} (S : State n) (q : Word) :
    (step (step S q true) q false).fresh = ∅ ∧
    (step (step S q true) q false).spent = S.fresh := by
  constructor <;> ext k
  · simp [step]
  · simp only [step, Finset.mem_union, Finset.mem_filter]
    by_cases htb : truth q k = true <;> simp [htb]

private lemma step_step_diff_ft {n : ℕ} (S : State n) (q : Word) :
    (step (step S q false) q true).fresh = ∅ ∧
    (step (step S q false) q true).spent = S.fresh := by
  constructor <;> ext k
  · simp [step]
  · simp only [step, Finset.mem_union, Finset.mem_filter]
    by_cases htb : truth q k = true <;> simp [htb]

private lemma liftTree_wins {n : ℕ} :
    ∀ (T : Tree n) (S : State n), Wins ⟨∅, viable S⟩ T → Wins S (liftTree T)
  | .leaf a, S, hW => by
    intro h a' hp k hk
    cases hp
    exact hW [] a (.leaf a) k (Or.inr ⟨(mem_viable_iff S k).mpr hk, rfl⟩)
  | .ask q y z, S, hW => by
    obtain ⟨hyw, hzw⟩ := (wins_ask_iff ⟨∅, viable S⟩ q y z).mp hW
    have hST_eq : (⟨∅, viable (step (step S q true) q true)⟩ : State n) =
        step ⟨∅, viable S⟩ q true := by
      apply state_ext <;> intro k
      · simp [step]
      · simp only [viable, Finset.mem_union, Finset.mem_filter, step, Finset.filter_empty,
          Finset.union_empty]
        by_cases htb : truth q k = true <;> simp [htb]
    have hSF_eq : (⟨∅, viable (step (step S q false) q false)⟩ : State n) =
        step ⟨∅, viable S⟩ q false := by
      apply state_ext <;> intro k
      · simp [step]
      · simp only [viable, Finset.mem_union, Finset.mem_filter, step, Finset.filter_empty,
          Finset.union_empty]
        by_cases htb : truth q k = true <;> simp [htb]
    have hYY : Wins (step (step S q true) q true) (liftTree y) :=
      liftTree_wins y _ (hST_eq ▸ hyw)
    have hNN : Wins (step (step S q false) q false) (liftTree z) :=
      liftTree_wins z _ (hSF_eq ▸ hzw)
    have hsub_fr : S.fresh ⊆ viable S := Finset.subset_union_left
    have hTF : Wins (step (step S q true) q false) (.ask q y z) := by
      have ⟨hfr, hsp⟩ := step_step_diff_tf S q
      have hsub : step (step S q true) q false = ⟨∅, S.fresh⟩ := by
        apply state_ext <;> intro k <;> simp [hfr, hsp]
      rw [hsub]
      exact @wins_mono_viable n ⟨∅, S.fresh⟩ ⟨∅, viable S⟩ (.ask q y z) (Finset.Subset.refl _) hsub_fr hW
    have hFT : Wins (step (step S q false) q true) (.ask q y z) := by
      have ⟨hfr, hsp⟩ := step_step_diff_ft S q
      have hsub : step (step S q false) q true = ⟨∅, S.fresh⟩ := by
        apply state_ext <;> intro k <;> simp [hfr, hsp]
      rw [hsub]
      exact @wins_mono_viable n ⟨∅, S.fresh⟩ ⟨∅, viable S⟩ (.ask q y z) (Finset.Subset.refl _) hsub_fr hW
    rw [liftTree, wins_ask_iff]
    exact ⟨(wins_ask_iff _ q _ _).mpr ⟨hYY, hTF⟩, (wins_ask_iff _ q _ _).mpr ⟨hFT, hNN⟩⟩

private lemma infix_is_suffix_of_no_right_ext {w u : Word}
    (hinf : w <:+: u) (ht : ¬ (w ++ [true] <:+: u)) (hf : ¬ (w ++ [false] <:+: u)) :
    w <:+ u := by
  rcases hinf with ⟨s, t, hst⟩
  cases t with
  | nil =>
    exact ⟨s, by simpa using hst⟩
  | cons b t' =>
    have hinf' : w ++ [b] <:+: u := ⟨s, t', by
      rw [← hst]
      simp [List.append_assoc]⟩
    cases b
    · exact absurd hinf' hf
    · exact absurd hinf' ht

private lemma suffix_eq_of_no_left_ext {w u : Word}
    (hsuf : w <:+ u) (ht : ¬ (true :: w <:+: u)) (hf : ¬ (false :: w <:+: u)) :
    u = w := by
  rcases hsuf with ⟨s, hs⟩
  rcases List.eq_nil_or_concat s with rfl | ⟨s', b, rfl⟩
  · simpa using hs.symm
  · have hinf : b :: w <:+: u := ⟨s', [], by
      rw [← hs]
      simp [List.append_assoc]⟩
    cases b
    · exact absurd hinf hf
    · exact absurd hinf ht

private lemma infix_eq_of_length_le {w u : Word} (hinf : w <:+: u) (hlen : u.length ≤ w.length) :
    u = w := by
  rcases hinf with ⟨s, t, hst⟩
  have hl := congrArg List.length hst
  simp only [List.length_append] at hl
  have hs0 : s = [] := List.eq_nil_of_length_eq_zero (by omega)
  have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hs0; subst ht0
  simpa using hst.symm

private noncomputable def leafFor {n : ℕ} (A : Finset (Candidate n)) : Tree n :=
  .leaf (if h : A.Nonempty then some h.choose else none)

private lemma leafFor_wins {n : ℕ} {A : Finset (Candidate n)} (hc : A.card ≤ 1) :
    Wins ⟨∅, A⟩ (leafFor A) := by
  intro h a hp k hk
  cases hp
  by_cases hne : A.Nonempty
  · rw [dif_pos hne]
    have hkA : k ∈ A := by
      rcases hk with ⟨hf, _⟩ | ⟨hs, _⟩
      · simp at hf
      · exact hs
    have heq : k = hne.choose := (Finset.card_le_one.mp hc) k hkA hne.choose hne.choose_spec
    simp [heq]
  · rw [dif_neg hne]
    rcases hk with ⟨hf, _⟩ | ⟨hs, _⟩
    · simp at hf
    · exact absurd ⟨k, hs⟩ hne

private noncomputable def buildLeft {n : ℕ} (L : ℕ) (w : Word) (A : Finset (Candidate n)) : Tree n :=
  if _hw : w.length < L then
    if _hc : 1 < A.card then
      let qT := true :: w
      let qF := false :: w
      let A_T := A.filter (fun k => truth qT k = true)
      let A_F := A.filter (fun k => truth qT k = false)
      let A_FT := A_F.filter (fun k => truth qF k = true)
      let A_FF := A_F.filter (fun k => truth qF k = false)
      .ask qT (buildLeft L qT A_T) (.ask qF (buildLeft L qF A_FT) (leafFor A_FF))
    else leafFor A
  else leafFor A
termination_by L - w.length

private lemma buildLeft_height {n : ℕ} (L : ℕ) (w : Word) (A : Finset (Candidate n)) :
    (buildLeft L w A).height ≤ 2 * (L - w.length) := by
  induction hd : L - w.length using Nat.strong_induction_on generalizing w A with
  | h m ih =>
    subst hd
    unfold buildLeft
    split_ifs with hw hc
    · have hd1 : L - (true :: w).length < L - w.length := by simp; omega
      have hd2 : L - (false :: w).length < L - w.length := by simp; omega
      have ih1 := ih (L - (true :: w).length) hd1 (true :: w)
        (A.filter (fun k => truth (true :: w) k = true)) rfl
      have ih2 := ih (L - (false :: w).length) hd2 (false :: w)
        ((A.filter (fun k => truth (true :: w) k = false)).filter
          (fun k => truth (false :: w) k = true)) rfl
      simp only [Tree.height, leafFor, List.length_cons] at ih1 ih2 ⊢
      omega
    · simp [leafFor, Tree.height]
    · simp [leafFor, Tree.height]

private lemma infix_of_cons_infix {b₁ : Bool} {w u : Word} (h : b₁ :: w <:+: u) : w <:+: u := by
  rcases h with ⟨s, t, hst⟩
  exact ⟨s ++ [b₁], t, by rw [← hst]; simp [List.append_assoc]⟩

private lemma buildLeft_wins {n : ℕ} (L : ℕ) (w : Word) (A : Finset (Candidate n))
    (hinv : ∀ k ∈ A, (binary k).length ≤ L ∧ w <:+: binary k ∧
      ¬ (w ++ [true] <:+: binary k) ∧ ¬ (w ++ [false] <:+: binary k)) :
    Wins ⟨∅, A⟩ (buildLeft L w A) := by
  induction hd : L - w.length using Nat.strong_induction_on generalizing w A with
  | h m ih =>
    subst hd
    unfold buildLeft
    split_ifs with hw hc
    · have hcard_FF : ((A.filter (fun k => truth (true :: w) k = false)).filter
          (fun k => truth (false :: w) k = false)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro k₁ hk₁ k₂ hk₂
        simp only [Finset.mem_filter, truth_eq_false_iff] at hk₁ hk₂
        obtain ⟨⟨hk₁A, hnt₁⟩, hnf₁⟩ := hk₁
        obtain ⟨⟨hk₂A, hnt₂⟩, hnf₂⟩ := hk₂
        have hsuf₁ := infix_is_suffix_of_no_right_ext (hinv k₁ hk₁A).2.1 (hinv k₁ hk₁A).2.2.1 (hinv k₁ hk₁A).2.2.2
        have hsuf₂ := infix_is_suffix_of_no_right_ext (hinv k₂ hk₂A).2.1 (hinv k₂ hk₂A).2.2.1 (hinv k₂ hk₂A).2.2.2
        have hb₁ := suffix_eq_of_no_left_ext hsuf₁ hnt₁ hnf₁
        have hb₂ := suffix_eq_of_no_left_ext hsuf₂ hnt₂ hnf₂
        exact binary_injective (hb₁.trans hb₂.symm)
      have hstep_q : ∀ (B : Finset (Candidate n)) (q : Word) (b : Bool),
          step (⟨∅, B⟩ : State n) q b = ⟨∅, B.filter (fun k => truth q k = b)⟩ := by
        intro B q b
        apply state_ext <;> intro k <;> simp [step]
      rw [wins_ask_iff, hstep_q, hstep_q]
      constructor
      · have hd1 : L - (true :: w).length < L - w.length := by simp; omega
        refine ih _ hd1 (true :: w) _ ?_ rfl
        intro k hk
        rw [Finset.mem_filter, truth_eq_true_iff] at hk
        obtain ⟨hkA, hinf⟩ := hk
        have hbase := hinv k hkA
        refine ⟨hbase.1, hinf, ?_, ?_⟩
        · intro hbad
          exact hbase.2.2.1 (infix_of_cons_infix (by simpa [List.cons_append] using hbad))
        · intro hbad
          exact hbase.2.2.2 (infix_of_cons_infix (by simpa [List.cons_append] using hbad))
      · rw [wins_ask_iff, hstep_q, hstep_q]
        constructor
        · have hd2 : L - (false :: w).length < L - w.length := by simp; omega
          refine ih _ hd2 (false :: w) _ ?_ rfl
          intro k hk
          rw [Finset.mem_filter, truth_eq_true_iff, Finset.mem_filter] at hk
          obtain ⟨⟨hkA, _⟩, hinf⟩ := hk
          have hbase := hinv k hkA
          refine ⟨hbase.1, hinf, ?_, ?_⟩
          · intro hbad
            exact hbase.2.2.1 (infix_of_cons_infix (by simpa [List.cons_append] using hbad))
          · intro hbad
            exact hbase.2.2.2 (infix_of_cons_infix (by simpa [List.cons_append] using hbad))
        · exact leafFor_wins hcard_FF
    · exact leafFor_wins (by omega)
    · have hcard : A.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro k₁ hk₁ k₂ hk₂
        have heq₁ := infix_eq_of_length_le (hinv k₁ hk₁).2.1 ((hinv k₁ hk₁).1.trans (by omega))
        have heq₂ := infix_eq_of_length_le (hinv k₂ hk₂).2.1 ((hinv k₂ hk₂).1.trans (by omega))
        exact binary_injective (heq₁.trans heq₂.symm)
      exact leafFor_wins hcard

private noncomputable def buildRight {n : ℕ} (L : ℕ) (w : Word) (A : Finset (Candidate n)) : Tree n :=
  if _hw : w.length < L then
    if _hc : 1 < A.card then
      let qT := w ++ [true]
      let qF := w ++ [false]
      let A_T := A.filter (fun k => truth qT k = true)
      let A_F := A.filter (fun k => truth qT k = false)
      let A_FT := A_F.filter (fun k => truth qF k = true)
      let A_FF := A_F.filter (fun k => truth qF k = false)
      .ask qT (buildRight L qT A_T) (.ask qF (buildRight L qF A_FT) (buildLeft L w A_FF))
    else leafFor A
  else buildLeft L w A
termination_by L - w.length

private lemma buildRight_height {n : ℕ} (L : ℕ) (w : Word) (A : Finset (Candidate n)) :
    (buildRight L w A).height ≤ 2 * (L - w.length) + 2 := by
  induction hd : L - w.length using Nat.strong_induction_on generalizing w A with
  | h m ih =>
    subst hd
    unfold buildRight
    split_ifs with hw hc
    · have hd1 : L - (w ++ [true]).length < L - w.length := by simp; omega
      have hd2 : L - (w ++ [false]).length < L - w.length := by simp; omega
      have ih1 := ih (L - (w ++ [true]).length) hd1 (w ++ [true])
        (A.filter (fun k => truth (w ++ [true]) k = true)) rfl
      have ih2 := ih (L - (w ++ [false]).length) hd2 (w ++ [false])
        ((A.filter (fun k => truth (w ++ [true]) k = false)).filter
          (fun k => truth (w ++ [false]) k = true)) rfl
      have hl := buildLeft_height L w ((A.filter (fun k => truth (w ++ [true]) k = false)).filter
        (fun k => truth (w ++ [false]) k = false))
      simp only [Tree.height, List.length_append, List.length_singleton] at ih1 ih2 ⊢
      omega
    · simp [leafFor, Tree.height]
    · exact (buildLeft_height L w A).trans (by omega)

private lemma buildRight_wins {n : ℕ} (L : ℕ) (w : Word) (A : Finset (Candidate n))
    (hinv : ∀ k ∈ A, (binary k).length ≤ L ∧ w <:+: binary k) :
    Wins ⟨∅, A⟩ (buildRight L w A) := by
  induction hd : L - w.length using Nat.strong_induction_on generalizing w A with
  | h m ih =>
    subst hd
    unfold buildRight
    split_ifs with hw hc
    · have hstep_q : ∀ (B : Finset (Candidate n)) (q : Word) (b : Bool),
          step (⟨∅, B⟩ : State n) q b = ⟨∅, B.filter (fun k => truth q k = b)⟩ := by
        intro B q b
        apply state_ext <;> intro k <;> simp [step]
      rw [wins_ask_iff, hstep_q, hstep_q]
      constructor
      · have hd1 : L - (w ++ [true]).length < L - w.length := by simp; omega
        refine ih _ hd1 (w ++ [true]) _ ?_ rfl
        intro k hk
        rw [Finset.mem_filter, truth_eq_true_iff] at hk
        exact ⟨(hinv k hk.1).1, hk.2⟩
      · rw [wins_ask_iff, hstep_q, hstep_q]
        constructor
        · have hd2 : L - (w ++ [false]).length < L - w.length := by simp; omega
          refine ih _ hd2 (w ++ [false]) _ ?_ rfl
          intro k hk
          rw [Finset.mem_filter, truth_eq_true_iff, Finset.mem_filter] at hk
          exact ⟨(hinv k hk.1.1).1, hk.2⟩
        · refine buildLeft_wins L w _ ?_
          intro k hk
          simp only [Finset.mem_filter, truth_eq_false_iff] at hk
          exact ⟨(hinv k hk.1.1).1, (hinv k hk.1.1).2, hk.1.2, hk.2⟩
    · exact leafFor_wins (by omega)
    · refine buildLeft_wins L w A ?_
      intro k hk
      have hlen : (binary k).length ≤ L := (hinv k hk).1
      refine ⟨hlen, (hinv k hk).2, ?_, ?_⟩
      · intro hbad
        have hl := hbad.length_le
        simp only [List.length_append, List.length_singleton] at hl
        omega
      · intro hbad
        have hl := hbad.length_le
        simp only [List.length_append, List.length_singleton] at hl
        omega

private lemma optimal_le_log_bound (n : ℕ) : optimal n ≤ 4 * n.log2 + 9 := by
  have hwin_ex : win (4 * n.log2 + 5) (initial n) = true := by
    let T₀ : Tree n := buildRight (n.log2 + 1) [true] Finset.univ
    have hT₀_w : Wins (⟨∅, viable (initial n)⟩ : State n) T₀ := by
      have hv : viable (initial n) = Finset.univ := by simp [viable, initial]
      rw [hv]
      exact buildRight_wins (n.log2 + 1) [true] Finset.univ fun k _ =>
        ⟨binary_length_le k, true_infix_binary k⟩
    have hT_w := liftTree_wins T₀ (initial n) hT₀_w
    have hT_h : (liftTree T₀).height ≤ 4 * n.log2 + 5 := by
      have h1 := liftTree_height T₀
      have h2 : T₀.height ≤ 2 * (n.log2 + 1 - [true].length) + 2 :=
        buildRight_height (n.log2 + 1) [true] (Finset.univ : Finset (Candidate n))
      simp only [List.length_singleton] at h2
      omega
    exact (win_iff_tree_exists _ _).mpr ⟨liftTree T₀, hT_h, hT_w⟩
  have hopt_le : ∀ h, win h (initial n) = true → optimal n ≤ h := by
    intro h hw
    dsimp [optimal]
    have hne : ((Finset.range (3 * (n - 1) + 1)).filter (fun j => win j (initial n) = true)).Nonempty :=
      ⟨3 * (n - 1), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), win_three_mul_pred n⟩⟩
    rw [dif_pos hne]
    by_cases hle : h ≤ 3 * (n - 1)
    · exact Finset.min'_le _ h (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hw⟩)
    · exact (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1).le.trans (by omega)
  exact (hopt_le (4 * n.log2 + 5) hwin_ex).trans (by omega)

end LogarithmicBound

section ExactThreeFour

private def lstep {n : ℕ} (fresh spent : List (Candidate n)) (q : Word) (b : Bool) :
    List (Candidate n) × List (Candidate n) :=
  (fresh.filter (fun k => truth q k == b),
   spent.filter (fun k => truth q k == b) ++ fresh.filter (fun k => truth q k != b))

private def listWins {n : ℕ} (fresh spent : List (Candidate n)) : Tree n → Bool
  | .leaf a => fresh.all (fun k => a == some k) && spent.all (fun k => a == some k)
  | .ask q y z =>
    let pT := lstep fresh spent q true
    let pF := lstep fresh spent q false
    listWins pT.1 pT.2 y && listWins pF.1 pF.2 z

private lemma listWins_sound {n : ℕ} :
    ∀ (T : Tree n) (S : State n) (fresh spent : List (Candidate n)),
      (∀ k, k ∈ S.fresh → k ∈ fresh) → (∀ k, k ∈ S.spent → k ∈ spent) →
      listWins fresh spent T = true → Wins S T
  | .leaf a, S, fresh, spent, hfr, hsp, hlw => by
    simp only [listWins, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hlw
    intro h a' hp k hk
    cases hp
    rcases hk with ⟨hf, _⟩ | ⟨hs, _⟩
    · exact (hlw.1 k (hfr k hf))
    · exact (hlw.2 k (hsp k hs))
  | .ask q y z, S, fresh, spent, hfr, hsp, hlw => by
    simp only [listWins, Bool.and_eq_true] at hlw
    rw [wins_ask_iff]
    refine ⟨listWins_sound y (step S q true) _ _ ?_ ?_ hlw.1,
            listWins_sound z (step S q false) _ _ ?_ ?_ hlw.2⟩
    · intro k hk
      simp only [step, Finset.mem_filter] at hk
      simp only [lstep, List.mem_filter, beq_iff_eq]
      exact ⟨hfr k hk.1, hk.2⟩
    · intro k hk
      simp only [step, Finset.mem_union, Finset.mem_filter] at hk
      simp only [lstep, List.mem_append, List.mem_filter, beq_iff_eq, bne_iff_ne]
      rcases hk with ⟨hks, htb⟩ | ⟨hkf, htb⟩
      · exact Or.inl ⟨hsp k hks, htb⟩
      · exact Or.inr ⟨hfr k hkf, htb⟩
    · intro k hk
      simp only [step, Finset.mem_filter] at hk
      simp only [lstep, List.mem_filter, beq_iff_eq]
      exact ⟨hfr k hk.1, hk.2⟩
    · intro k hk
      simp only [step, Finset.mem_union, Finset.mem_filter] at hk
      simp only [lstep, List.mem_append, List.mem_filter, beq_iff_eq, bne_iff_ne]
      rcases hk with ⟨hks, htb⟩ | ⟨hkf, htb⟩
      · exact Or.inl ⟨hsp k hks, htb⟩
      · exact Or.inr ⟨hfr k hkf, htb⟩

private def tree4 : Tree 4 :=
  .ask [false]
    (.ask [false, false]
      (.ask [false, false]
        (.leaf (some 3))
        (.ask [false, false] (.leaf (some 3)) (.leaf (some 1))))
      (.ask [false]
        (.ask [false, false]
          (.ask [false, false] (.leaf (some 3)) (.leaf (some 1)))
          (.leaf (some 1)))
        (.ask [false]
          (.leaf (some 1))
          (.ask [true, true] (.leaf (some 2)) (.leaf (some 0))))))
    (.ask [true, true]
      (.ask [true, true]
        (.leaf (some 2))
        (.ask [true, true] (.leaf (some 2)) (.leaf (some 0))))
      (.ask [false]
        (.ask [false, false]
          (.leaf (some 3))
          (.ask [false] (.leaf (some 1)) (.leaf (some 0))))
        (.ask [true, true]
          (.ask [true, true] (.leaf (some 2)) (.leaf (some 0)))
          (.leaf (some 0)))))

private def restrictTree3 : Tree 4 → Tree 3
  | .leaf none => .leaf none
  | .leaf (some 0) => .leaf (some 0)
  | .leaf (some 1) => .leaf (some 1)
  | .leaf (some 2) => .leaf (some 2)
  | .leaf (some 3) => .leaf none
  | .ask q y z => .ask q (restrictTree3 y) (restrictTree3 z)

private def tree3 : Tree 3 := restrictTree3 tree4

private lemma tree4_height : tree4.height = 5 := rfl
private lemma tree3_height : tree3.height = 5 := rfl

private lemma tree4_listWins : listWins (List.finRange 4) [] tree4 = true := by decide
private lemma tree3_listWins : listWins (List.finRange 3) [] tree3 = true := by decide

private lemma tree4_wins : Wins (initial 4) tree4 :=
  listWins_sound tree4 (initial 4) (List.finRange 4) []
    (fun k _ => List.mem_finRange k) (fun _ h => by simp [initial] at h) tree4_listWins

private lemma tree3_wins : Wins (initial 3) tree3 :=
  listWins_sound tree3 (initial 3) (List.finRange 3) []
    (fun k _ => List.mem_finRange k) (fun _ h => by simp [initial] at h) tree3_listWins

private lemma win_four_three_false : win 4 (initial 3) = false := by
  by_contra htrue
  have hw : win 4 (initial 3) = true := Bool.eq_true_of_not_eq_false htrue
  obtain ⟨T, hT, hW⟩ := (win_iff_tree_exists 4 (initial 3)).mp hw
  cases T with
  | leaf a =>
    have hc := (wins_leaf_iff (initial 3)).mp ⟨a, hW⟩
    simp [viable, initial] at hc
  | ask q y z =>
    simp only [Tree.height] at hT
    obtain ⟨hyw, hzw⟩ := (wins_ask_iff (initial 3) q y z).mp hW
    have hd : Disjoint (initial 3).fresh (initial 3).spent := by simp [initial]
    have hy := cap_le_pow 3 (step (initial 3) q true) y (disjoint_step q true hd) (by omega) hyw
    have hz := cap_le_pow 3 (step (initial 3) q false) z (disjoint_step q false hd) (by omega) hzw
    have hsplit : ((step (initial 3) q true).fresh.card + (step (initial 3) q false).fresh.card) = 3 := by
      simp only [step, initial]
      simpa [Finset.card_univ, Fintype.card_fin] using
        card_filter_true_add_false (Finset.univ : Finset (Fin 3)) (fun k => truth q k)
    have hspT : (step (initial 3) q true).spent.card = (step (initial 3) q false).fresh.card := by
      simp only [step, initial, Finset.filter_empty, Finset.empty_union]
      exact congrArg Finset.card (Finset.filter_congr fun k _ => by simp only [ne_eq, Bool.not_eq_true])
    have hspF : (step (initial 3) q false).spent.card = (step (initial 3) q true).fresh.card := by
      simp only [step, initial, Finset.filter_empty, Finset.empty_union]
      exact congrArg Finset.card (Finset.filter_congr fun k _ => by simp only [ne_eq, Bool.not_eq_false])
    rw [hspT] at hy
    rw [hspF] at hz
    change _ ≤ 8 at hy
    change _ ≤ 8 at hz
    omega

end ExactThreeFour

theorem solution : type_of% @OMA.S_mo_339662.main := by
  have hopt_iff : ∀ n h : ℕ, optimal n ≤ h ↔ ∃ T : Tree n, T.height ≤ h ∧ Wins (initial n) T := by
    intro n h
    have hchoices_ne : ((Finset.range (3 * (n - 1) + 1)).filter
        (fun j => win j (initial n) = true)).Nonempty :=
      ⟨3 * (n - 1), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), win_three_mul_pred n⟩⟩
    have hopt_win : win (optimal n) (initial n) = true := by
      dsimp [optimal]
      rw [dif_pos hchoices_ne]
      exact (Finset.mem_filter.mp (Finset.min'_mem _ hchoices_ne)).2
    have hopt_min : ∀ j, win j (initial n) = true → optimal n ≤ j := by
      intro j hj
      dsimp [optimal]
      rw [dif_pos hchoices_ne]
      by_cases hle : j ≤ 3 * (n - 1)
      · exact Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj⟩)
      · exact (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem _ hchoices_ne)).1).le.trans (by omega)
    constructor
    · intro hle
      exact (win_iff_tree_exists h (initial n)).mp (win_mono hle hopt_win)
    · intro hex
      exact hopt_min h ((win_iff_tree_exists h (initial n)).mpr hex)
  have hpart1 : ∀ (n h : ℕ) (S : State n),
      (win h S = true ↔ ∃ T : Tree n, T.height ≤ h ∧ Wins S T) ∧
      (1 < (viable S).card → win (h + 1) S = true →
        ∃ q, winningQuestion false h S = some q ∧ ∀ b, win h (step S q b) = true) ∧
      (∀ q, win (h + 1) S = false →
        let child := step S q (respond h S q)
        win h child = false ∧ 1 < (viable child).card) := fun n h S =>
    ⟨win_iff_tree_exists h S, winningQuestion_false_spec, fun q => respond_spec q⟩
  have hpart2 : ∀ (n h : ℕ) (S : State n),
      (exactWin h S = true ↔ ∃ T : Tree n, FixedDepth T h ∧ WinsBy true S T) ∧
      (exactWin (h + 1) S = true →
        ∃ q, winningQuestion true h S = some q ∧ ∀ b, exactWin h (step S q b) = true) ∧
      (∀ q, exactWin (h + 1) S = false →
        let child := step S q (!(exactWin h (step S q true)))
        exactWin h child = false ∧ 1 < (viable child).card) := fun n h S =>
    ⟨exactWin_iff_tree_exists h S, winningQuestion_true_spec, fun q => exactRespond_spec q⟩
  have hpart3 : ∀ n : ℕ,
      (∀ h, optimal n ≤ h ↔ ∃ T : Tree n, T.height ≤ h ∧ Wins (initial n) T) ∧
      (optimal n + 1) * n ≤ 2 ^ optimal n ∧ optimal n ≤ 4 * n.log2 + 9 ∧
      0 < exactOptimal n ∧ exactOptimal n ≤ 4 * n.log2 + 9 ∧
      exactWin (exactOptimal n) (initial n) = true ∧
      (∀ h, 0 < h → exactWin h (initial n) = true → exactOptimal n ≤ h) := by
    intro n
    have hlog : optimal n ≤ 4 * n.log2 + 9 := optimal_le_log_bound n
    have hvol : (optimal n + 1) * n ≤ 2 ^ optimal n := by
      obtain ⟨T, hT, hW⟩ := (hopt_iff n (optimal n)).mp (le_refl _)
      have hcap := cap_le_pow (optimal n) (initial n) T (by simp [initial]) hT hW
      simpa [initial, mul_comm] using hcap
    let h₀ := max 1 (optimal n)
    have hh₀_pos : 0 < h₀ := by omega
    have hh₀_le : h₀ ≤ 4 * n.log2 + 9 := by omega
    have hh₀_exact : exactWin h₀ (initial n) = true := by
      have hwin_h₀ : win h₀ (initial n) = true :=
        (win_iff_tree_exists h₀ (initial n)).mpr ((hopt_iff n h₀).mp (by omega))
      exact exactWin_of_win hwin_h₀
    have hexact_ne : ((Finset.range (4 * n.log2 + 9 + 1)).filter
        (fun h => 0 < h ∧ exactWin h (initial n) = true)).Nonempty :=
      ⟨h₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hh₀_pos, hh₀_exact⟩⟩
    have hexact_mem := Finset.mem_filter.mp (Finset.min'_mem _ hexact_ne)
    have hexact_eq : exactOptimal n = ((Finset.range (4 * n.log2 + 9 + 1)).filter
        (fun h => 0 < h ∧ exactWin h (initial n) = true)).min' hexact_ne := by
      dsimp [exactOptimal]
      rw [dif_pos hexact_ne]
    have hexact_min : ∀ h, 0 < h → exactWin h (initial n) = true → exactOptimal n ≤ h := by
      intro h hhpos hhw
      rw [hexact_eq]
      by_cases hle : h ≤ 4 * n.log2 + 9
      · exact Finset.min'_le _ h (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hhpos, hhw⟩)
      · exact (Finset.mem_range.mp hexact_mem.1).le.trans (by omega)
    refine ⟨hopt_iff n, hvol, hlog, ?_, ?_, ?_, hexact_min⟩
    · rw [hexact_eq]; exact hexact_mem.2.1
    · rw [hexact_eq]; have := Finset.mem_range.mp hexact_mem.1; omega
    · rw [hexact_eq]; exact hexact_mem.2.2
  have hopt3 : optimal 3 = 5 := by
    have hle5 : optimal 3 ≤ 5 := (hopt_iff 3 5).mpr ⟨tree3, tree3_height.le, tree3_wins⟩
    have hnot4 : ¬ optimal 3 ≤ 4 := by
      intro h4
      obtain ⟨T, hT, hW⟩ := (hopt_iff 3 4).mp h4
      have hwt := (win_iff_tree_exists 4 (initial 3)).mpr ⟨T, hT, hW⟩
      rw [win_four_three_false] at hwt
      exact Bool.false_ne_true hwt
    omega
  have hopt4 : optimal 4 = 5 := by
    have hle5 : optimal 4 ≤ 5 := (hopt_iff 4 5).mpr ⟨tree4, tree4_height.le, tree4_wins⟩
    have hvol := (hpart3 4).2.1
    have hgt4 : 4 < optimal 4 := by
      by_contra hle4
      have hbad : ∀ k ≤ 4, ¬ (k + 1) * 4 ≤ 2 ^ k := by decide
      exact hbad (optimal 4) (by omega) hvol
    omega
  exact ⟨hpart1, hpart2, hpart3, hopt3, hopt4⟩

end OMA.P_mo_339662

theorem OMA.solution : type_of% @OMA.S_mo_339662.main :=
  OMA.P_mo_339662.solution
