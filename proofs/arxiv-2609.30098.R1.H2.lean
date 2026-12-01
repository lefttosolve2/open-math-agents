import OMAReductions.R_arxiv_2609_30098_R1

-- Step arxiv-2609.30098.R1.H2: hypothesis H2 of reduction arxiv-2609.30098.R1
-- Credit: @flash631

namespace OMA_Arxiv260930098_R1_H2

open scoped BigOperators Classical
open OMA.S_arxiv_2609_30098

/-! ### Section 1: AttachmentChoices step equivalence and cardinality -/

private def attachStepEquiv {n : ℕ} (hn : 1 ≤ n) :
    AttachmentChoices (n + 1) ≃ AttachmentChoices n × Fin n where
  toFun a :=
    (fun i : Fin (n - 1) => a ⟨i.val, by omega⟩,
      ⟨(a ⟨n - 1, by omega⟩).val, by have := (a ⟨n - 1, by omega⟩).isLt; omega⟩)
  invFun p i :=
    if h : i.val < n - 1 then p.1 ⟨i.val, h⟩ else ⟨p.2.val, by omega⟩
  left_inv a := by
    funext i
    by_cases h : i.val < n - 1
    · rw [dif_pos h]
    · rw [dif_neg h]
      apply Fin.ext
      dsimp only
      have hi : (⟨n - 1, by omega⟩ : Fin ((n + 1) - 1)) = i := Fin.ext (by omega)
      exact congrArg (fun j : Fin ((n + 1) - 1) => (a j).val) hi
  right_inv p := by
    rcases p with ⟨a₀, v⟩
    apply Prod.ext
    · funext i
      dsimp only
      rw [dif_pos i.isLt]
    · apply Fin.ext
      dsimp only
      rw [dif_neg (by omega)]

private lemma card_attachmentChoices (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (AttachmentChoices n) = (n - 1).factorial := by
  cases n with
  | zero => omega
  | succ r =>
    induction r with
    | zero =>
      simp [AttachmentChoices, Fintype.card_pi]
    | succ r ih =>
      rw [Fintype.card_congr (attachStepEquiv (by omega : 1 ≤ r + 1)),
        Fintype.card_prod, Fintype.card_fin, ih (by omega),
        Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.factorial_succ, mul_comm]

private lemma card_attachmentChoices_pos (n : ℕ) (hn : 1 ≤ n) :
    0 < Fintype.card (AttachmentChoices n) := by
  rw [card_attachmentChoices n hn]
  exact Nat.factorial_pos _

private lemma single_add_le_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    {a b : ι} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    f a + f b ≤ ∑ x ∈ s, f x := by
  have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  rw [← Finset.add_sum_erase s f ha, ← Finset.add_sum_erase (s.erase a) f hb']
  omega

/-! ### Section 2: Seed ancestors, family sizes, and Polya-urn uniformity -/

private def seedVal {n : ℕ} (k : ℕ) (a : AttachmentChoices n) (v : ℕ) : ℕ :=
  if h1 : v < k then v
  else if h2 : v < n then
    if h3 : 0 < v then
      seedVal k a (a ⟨v - 1, by omega⟩).val
    else v
  else v
termination_by v
decreasing_by
  have := (a ⟨v - 1, by omega⟩).isLt
  omega

private lemma seedVal_of_lt {n : ℕ} (k : ℕ) (a : AttachmentChoices n) {v : ℕ} (hv : v < k) :
    seedVal k a v = v := by
  rw [seedVal, dif_pos hv]

private lemma seedVal_of_ge {n : ℕ} (k : ℕ) (a : AttachmentChoices n) {v : ℕ}
    (hkv : k ≤ v) (hvn : v < n) (hv0 : 0 < v) :
    seedVal k a v = seedVal k a (a ⟨v - 1, by omega⟩).val := by
  rw [seedVal, dif_neg (by omega), dif_pos hvn, dif_pos hv0]

private lemma seedVal_lt {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (a : AttachmentChoices n) :
    ∀ v : ℕ, v < n → seedVal k a v < k := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hvn
    by_cases hvk : v < k
    · rw [seedVal_of_lt k a hvk]
      exact hvk
    · have hv0 : 0 < v := by omega
      rw [seedVal_of_ge k a (by omega) hvn hv0]
      have hp : (a ⟨v - 1, by omega⟩).val < v := by
        have := (a ⟨v - 1, by omega⟩).isLt
        omega
      exact ih _ hp (by omega)

private lemma seedVal_step_lt {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (a : AttachmentChoices (n + 1)) :
    ∀ v : ℕ, v < n → seedVal k a v = seedVal k (attachStepEquiv hn a).1 v := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hvn
    by_cases hvk : v < k
    · rw [seedVal_of_lt k a hvk, seedVal_of_lt k _ hvk]
    · have hv0 : 0 < v := by omega
      rw [seedVal_of_ge k a (by omega) (by omega) hv0,
        seedVal_of_ge k (attachStepEquiv hn a).1 (by omega) hvn hv0]
      have hpar : (a ⟨v - 1, by omega⟩).val = ((attachStepEquiv hn a).1 ⟨v - 1, by omega⟩).val := rfl
      have hp : (a ⟨v - 1, by omega⟩).val < v := by
        have := (a ⟨v - 1, by omega⟩).isLt
        omega
      rw [hpar]
      exact ih _ (by omega) (by omega)

private lemma seedVal_step_last {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (a : AttachmentChoices (n + 1)) :
    seedVal k a n = seedVal k (attachStepEquiv hn a).1 (attachStepEquiv hn a).2.val := by
  rw [seedVal_of_ge k a hkn (Nat.lt_succ_self n) (by omega)]
  have hpar : (a ⟨n - 1, by omega⟩).val = (attachStepEquiv hn a).2.val := rfl
  rw [hpar]
  exact seedVal_step_lt hn hk a _ (attachStepEquiv hn a).2.isLt

private def seed {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (a : AttachmentChoices n) (v : Fin n) :
    Fin k :=
  ⟨seedVal k a v.val, seedVal_lt hk hkn a v.val v.isLt⟩

private lemma seed_of_lt {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (a : AttachmentChoices n)
    (v : Fin n) (hv : v.val < k) :
    seed hk hkn a v = ⟨v.val, hv⟩ :=
  Fin.ext (seedVal_of_lt k a hv)

private lemma seed_step_lt {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (a : AttachmentChoices (n + 1)) (v : Fin n) :
    seed hk (by omega) a ⟨v.val, by omega⟩ = seed hk hkn (attachStepEquiv hn a).1 v :=
  Fin.ext (seedVal_step_lt hn hk a v.val v.isLt)

private lemma seed_step_last {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (a : AttachmentChoices (n + 1)) :
    seed hk (by omega) a ⟨n, Nat.lt_succ_self n⟩ =
      seed hk hkn (attachStepEquiv hn a).1 (attachStepEquiv hn a).2 :=
  Fin.ext (seedVal_step_last hn hk hkn a)

private noncomputable def famSize {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (a : AttachmentChoices n) (c : Fin k) : ℕ :=
  (Finset.univ.filter (fun v : Fin n => seed hk hkn a v = c)).card

private lemma famSize_pos {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (a : AttachmentChoices n) (c : Fin k) :
    1 ≤ famSize hk hkn a c := by
  unfold famSize
  apply Finset.card_pos.mpr
  refine ⟨⟨c.val, by omega⟩, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact seed_of_lt hk hkn a ⟨c.val, by omega⟩ c.isLt

private lemma famSize_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (a : AttachmentChoices n) (c : Fin k) :
    famSize hk hkn a c ≤ n := by
  unfold famSize
  exact (Finset.card_filter_le _ _).trans (by simp)

private lemma sum_famSize {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (a : AttachmentChoices n) :
    ∑ c : Fin k, famSize hk hkn a c = n := by
  have h := Finset.card_eq_sum_card_fiberwise (f := seed hk hkn a)
    (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin k)))
    (fun _ _ => Finset.mem_univ _)
  simpa [famSize] using h.symm

private lemma famSize_step {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (a : AttachmentChoices (n + 1)) (c : Fin k) :
    famSize hk (by omega) a c =
      famSize hk hkn (attachStepEquiv hn a).1 c +
        if c = seed hk hkn (attachStepEquiv hn a).1 (attachStepEquiv hn a).2 then 1 else 0 := by
  unfold famSize
  let A := Finset.univ.filter (fun v : Fin (n + 1) => v.val < n ∧ seed hk (by omega) a v = c)
  let B := Finset.univ.filter (fun v : Fin (n + 1) => v.val = n ∧ seed hk (by omega) a v = c)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_filter]
    intro v _ h1 h2
    omega
  have hunion : Finset.univ.filter (fun v : Fin (n + 1) => seed hk (by omega) a v = c) = A ∪ B := by
    ext v
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro h
      by_cases hlt : v.val < n
      · exact Or.inl ⟨hlt, h⟩
      · exact Or.inr ⟨by omega, h⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  have hA : A.card = (Finset.univ.filter (fun v : Fin n => seed hk hkn (attachStepEquiv hn a).1 v = c)).card := by
    refine Finset.card_bij (fun v hv => ⟨v.val, (Finset.mem_filter.mp hv).2.1⟩) ?_ ?_ ?_
    · intro v hv
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have h1 := seed_step_lt hn hk hkn a ⟨v.val, hv.1⟩
      have hv_eq : (⟨v.val, by omega⟩ : Fin (n + 1)) = v := Fin.ext rfl
      rw [hv_eq, hv.2] at h1
      exact h1.symm
    · intro v₁ _ v₂ _ h
      exact Fin.ext (congrArg Fin.val h)
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨⟨u.val, by omega⟩, ?_, Fin.ext rfl⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨u.isLt, by rw [seed_step_lt hn hk hkn a u, hu]⟩
  have hB : B.card =
      if c = seed hk hkn (attachStepEquiv hn a).1 (attachStepEquiv hn a).2 then 1 else 0 := by
    by_cases hc : c = seed hk hkn (attachStepEquiv hn a).1 (attachStepEquiv hn a).2
    · rw [if_pos hc]
      have heq : B = {⟨n, Nat.lt_succ_self n⟩} := by
        ext v
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hv; exact Fin.ext hv.1
        · rintro rfl
          exact ⟨rfl, by rw [seed_step_last hn hk hkn a, hc]⟩
      rw [heq, Finset.card_singleton]
    · rw [if_neg hc]
      have heq : B = ∅ := by
        ext v
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hv1, hv2⟩
        have hv : v = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hv1
        rw [hv, seed_step_last hn hk hkn a] at hv2
        exact hc hv2.symm
      rw [heq, Finset.card_empty]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hA, hB]

private abbrev Comp (n k : ℕ) :=
  { s : Fin k → Fin (n + 1) // (∀ c : Fin k, 1 ≤ (s c).val) ∧ ∑ c : Fin k, (s c).val = n }

private noncomputable def famSizeComp {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (a : AttachmentChoices n) : Comp n k :=
  ⟨fun c => ⟨famSize hk hkn a c, Nat.lt_succ_of_le (famSize_le hk hkn a c)⟩,
    ⟨famSize_pos hk hkn a, sum_famSize hk hkn a⟩⟩

private lemma card_famSizeComp_eq (k : ℕ) (hk : 1 ≤ k) :
    ∀ (d : ℕ) (s : Comp (k + d) k),
      (Finset.univ.filter (fun a : AttachmentChoices (k + d) =>
        famSizeComp hk (Nat.le_add_right k d) a = s)).card =
      (k - 1).factorial * d.factorial := by
  intro d
  induction d with
  | zero =>
    intro s
    have hs1 : ∀ c : Fin k, (s.1 c).val = 1 := by
      have hsub : ∑ c : Fin k, ((s.1 c).val - 1) = 0 := by
        have hadd : ∑ c : Fin k, ((s.1 c).val - 1) + k = ∑ c : Fin k, (s.1 c).val := by
          have hk1 : ∑ _c : Fin k, (1 : ℕ) = k := by simp
          rw [← hk1, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro c _
          exact Nat.sub_add_cancel (s.2.1 c)
        have hsum := s.2.2
        omega
      intro c
      have hle := Finset.single_le_sum (f := fun x : Fin k => (s.1 x).val - 1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
      have hge := s.2.1 c
      omega
    have hall : ∀ a : AttachmentChoices (k + 0),
        famSizeComp hk (Nat.le_add_right k 0) a = s := by
      intro a
      apply Subtype.ext
      funext c
      apply Fin.ext
      dsimp only [famSizeComp]
      have ha_eq : famSize hk (Nat.le_add_right k 0) a c = 1 := by
        unfold famSize
        have heq : Finset.univ.filter (fun v : Fin (k + 0) =>
            seed hk (Nat.le_add_right k 0) a v = c) = {⟨c.val, by omega⟩} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          rw [seed_of_lt hk (Nat.le_add_right k 0) a v (by omega)]
          exact ⟨fun h => Fin.ext (congrArg Fin.val h), fun h => Fin.ext (congrArg Fin.val h)⟩
        rw [heq, Finset.card_singleton]
      rw [ha_eq, hs1 c]
    have hfilt : Finset.univ.filter (fun a : AttachmentChoices (k + 0) =>
        famSizeComp hk (Nat.le_add_right k 0) a = s) = Finset.univ := by
      ext a; simp [hall a]
    rw [hfilt, Finset.card_univ, card_attachmentChoices (k + 0) (by omega),
      Nat.add_zero, Nat.factorial_zero, mul_one]
  | succ d ih =>
    intro s
    let n := k + d
    have hn : 1 ≤ n := by dsimp [n]; omega
    have hkn : k ≤ n := Nat.le_add_right k d
    have hstep_card :
        (Finset.univ.filter (fun a : AttachmentChoices (n + 1) =>
          famSizeComp hk (by omega) a = s)).card =
        (Finset.univ.filter (fun p : AttachmentChoices n × Fin n =>
          ∀ c : Fin k, famSize hk hkn p.1 c +
            (if c = seed hk hkn p.1 p.2 then 1 else 0) = (s.1 c).val)).card := by
      refine Finset.card_bij (fun a _ => attachStepEquiv hn a) ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        intro c
        rw [← famSize_step hn hk hkn a c]
        have := congrArg (fun x : Comp (n + 1) k => (x.1 c).val) ha
        exact this
      · intro a₁ _ a₂ _ h
        exact (attachStepEquiv hn).injective h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨(attachStepEquiv hn).symm p, ?_, (attachStepEquiv hn).apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply Subtype.ext
        funext c
        apply Fin.ext
        dsimp only [famSizeComp]
        rw [famSize_step hn hk hkn ((attachStepEquiv hn).symm p) c,
          (attachStepEquiv hn).apply_symm_apply p]
        exact hp c
    change (Finset.univ.filter (fun a : AttachmentChoices (n + 1) =>
      famSizeComp hk (by omega) a = s)).card = (k - 1).factorial * (d + 1).factorial
    rw [hstep_card]
    let T := Finset.univ.filter (fun p : AttachmentChoices n × Fin n =>
      ∀ c : Fin k, famSize hk hkn p.1 c +
        (if c = seed hk hkn p.1 p.2 then 1 else 0) = (s.1 c).val)
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : AttachmentChoices n × Fin n =>
        seed hk hkn p.1 p.2) (s := T) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have hfiber : ∀ c₀ : Fin k,
        (T.filter (fun p => seed hk hkn p.1 p.2 = c₀)).card =
          ((s.1 c₀).val - 1) * ((k - 1).factorial * d.factorial) := by
      intro c₀
      by_cases hs0 : (s.1 c₀).val = 1
      · have hempty : T.filter (fun p => seed hk hkn p.1 p.2 = c₀) = ∅ := by
          ext p
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨hall, hseed⟩
          have hc0 := hall c₀
          rw [hseed, if_pos rfl, hs0] at hc0
          have hpos := famSize_pos hk hkn p.1 c₀
          omega
        rw [hempty, Finset.card_empty, hs0, Nat.sub_self, zero_mul]
      · have hs0_ge : 2 ≤ (s.1 c₀).val := by have := s.2.1 c₀; omega
        let s' : Comp n k :=
          ⟨fun c =>
            if hc : c = c₀ then ⟨(s.1 c).val - 1, by have := (s.1 c).isLt; dsimp [n]; omega⟩
            else ⟨(s.1 c).val, by
              have hpair := single_add_le_sum Finset.univ (fun x : Fin k => (s.1 x).val)
                (Finset.mem_univ c) (Finset.mem_univ c₀) hc
              have hsum := s.2.2
              omega⟩,
            by
              constructor
              · intro c
                by_cases hc : c = c₀
                · subst hc; simp only [dif_pos rfl]; omega
                · simp only [dif_neg hc]; exact s.2.1 c
              · have hsum_eq : ∑ c : Fin k,
                    ((if hc : c = c₀ then (⟨(s.1 c).val - 1, by have := (s.1 c).isLt; dsimp [n]; omega⟩ : Fin (n + 1))
                      else ⟨(s.1 c).val, by
                        have hpair := single_add_le_sum Finset.univ (fun x : Fin k => (s.1 x).val)
                          (Finset.mem_univ c) (Finset.mem_univ c₀) hc
                        have hsum := s.2.2
                        omega⟩).val) + 1 = ∑ c : Fin k, (s.1 c).val := by
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀),
                    ← Finset.add_sum_erase Finset.univ (fun c : Fin k => (s.1 c).val) (Finset.mem_univ c₀)]
                  have hrest : ∑ c ∈ Finset.univ.erase c₀,
                      ((if hc : c = c₀ then (⟨(s.1 c).val - 1, by have := (s.1 c).isLt; dsimp [n]; omega⟩ : Fin (n + 1))
                        else ⟨(s.1 c).val, by
                          have hpair := single_add_le_sum Finset.univ (fun x : Fin k => (s.1 x).val)
                            (Finset.mem_univ c) (Finset.mem_univ c₀) hc
                          have hsum := s.2.2
                          omega⟩).val) =
                      ∑ c ∈ Finset.univ.erase c₀, (s.1 c).val := by
                    apply Finset.sum_congr rfl
                    intro c hc
                    have hne : c ≠ c₀ := (Finset.mem_erase.mp hc).1
                    simp only [dif_neg hne]
                  rw [hrest, dif_pos rfl]
                  dsimp only
                  omega
                have hsum := s.2.2
                omega⟩
        let A₀ := Finset.univ.filter (fun a₀ : AttachmentChoices n => famSizeComp hk hkn a₀ = s')
        have hmaps : ((T.filter (fun p => seed hk hkn p.1 p.2 = c₀)) : Set _).MapsTo Prod.fst A₀ := by
          intro p hp
          simp only [Finset.mem_coe, T, A₀, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          apply Subtype.ext
          funext c
          apply Fin.ext
          dsimp only [famSizeComp, s']
          have hc := hp.1 c
          rw [hp.2] at hc
          by_cases hcc : c = c₀
          · rw [dif_pos hcc]; rw [if_pos hcc] at hc; dsimp only; omega
          · rw [dif_neg hcc]; rw [if_neg hcc] at hc; dsimp only; omega
        rw [Finset.card_eq_sum_card_fiberwise hmaps]
        have hinner : ∀ a₀ ∈ A₀,
            ((T.filter (fun p => seed hk hkn p.1 p.2 = c₀)).filter (fun p => p.1 = a₀)).card =
              (s.1 c₀).val - 1 := by
          intro a₀ ha₀
          simp only [A₀, Finset.mem_filter, Finset.mem_univ, true_and] at ha₀
          have hfa₀ : ∀ c : Fin k, famSize hk hkn a₀ c = (s'.1 c).val := fun c =>
            congrArg (fun x : Comp n k => (x.1 c).val) ha₀
          have hbij :
              ((T.filter (fun p => seed hk hkn p.1 p.2 = c₀)).filter (fun p => p.1 = a₀)).card =
                famSize hk hkn a₀ c₀ := by
            unfold famSize
            refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
              rw [← hp.2]
              exact hp.1.2
            · intro p₁ hp₁ p₂ hp₂ h
              simp only [Finset.mem_filter] at hp₁ hp₂
              exact Prod.ext (hp₁.2.trans hp₂.2.symm) h
            · intro v hv
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
              refine ⟨(a₀, v), ?_, rfl⟩
              simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨⟨fun c => ?_, hv⟩, rfl⟩
              rw [hv, hfa₀ c]
              dsimp only [s']
              by_cases hcc : c = c₀
              · subst hcc; rw [dif_pos rfl, if_pos rfl]; dsimp only; omega
              · rw [dif_neg hcc, if_neg hcc]; dsimp only; omega
          rw [hbij, hfa₀ c₀]
          dsimp only [s']
          rw [dif_pos rfl]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
        have hA₀ : A₀.card = (k - 1).factorial * d.factorial := ih s'
        rw [hA₀]
    rw [Finset.sum_congr rfl (fun c₀ _ => hfiber c₀), ← Finset.sum_mul]
    have hsum_sub : ∑ c₀ : Fin k, ((s.1 c₀).val - 1) = d + 1 := by
      have hadd : ∑ c₀ : Fin k, ((s.1 c₀).val - 1) + k = ∑ c₀ : Fin k, (s.1 c₀).val := by
        have hk1 : ∑ _c : Fin k, (1 : ℕ) = k := by simp
        rw [← hk1, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro c _
        exact Nat.sub_add_cancel (s.2.1 c)
      have hsum := s.2.2
      omega
    rw [hsum_sub, Nat.factorial_succ]
    ring

private lemma card_comp_mul (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (hkn : k ≤ n) :
    Fintype.card (Comp n k) * ((k - 1).factorial * (n - k).factorial) = (n - 1).factorial := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := famSizeComp hk (Nat.le_add_right k d))
    (s := (Finset.univ : Finset (AttachmentChoices (k + d))))
    (t := (Finset.univ : Finset (Comp (k + d) k)))
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, card_attachmentChoices (k + d) (by omega)] at hfib
  have hterm : ∀ s ∈ (Finset.univ : Finset (Comp (k + d) k)),
      (Finset.univ.filter (fun a : AttachmentChoices (k + d) =>
        famSizeComp hk (Nat.le_add_right k d) a = s)).card =
      (k - 1).factorial * d.factorial := fun s _ => card_famSizeComp_eq k hk d s
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hfib
  simpa [Nat.add_sub_cancel_left] using hfib.symm

private lemma card_comp_eq_r_le_one {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (c : Fin k) (r : ℕ)
    (hr : 1 ≤ r) :
    (Finset.univ.filter (fun s : Comp n k => (s.1 c).val = r)).card ≤
      (Finset.univ.filter (fun s : Comp n k => (s.1 c).val = 1)).card := by
  let c' : Fin k := if c.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hne : c ≠ c' := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only [c'] at hv
    split_ifs at hv <;> dsimp only at hv <;> omega
  let f : Comp n k → Comp n k := fun s =>
    if hs : (s.1 c).val = r then
      ⟨fun d =>
        if hd1 : d = c then ⟨1, by omega⟩
        else if hd2 : d = c' then ⟨(s.1 c').val + (r - 1), by
          have hpair := single_add_le_sum Finset.univ (fun x : Fin k => (s.1 x).val)
            (Finset.mem_univ c) (Finset.mem_univ c') hne
          have hsum := s.2.2
          omega⟩
        else s.1 d,
      by
        constructor
        · intro d
          by_cases hd1 : d = c
          · rw [dif_pos hd1]; exact le_rfl
          · by_cases hd2 : d = c'
            · rw [dif_neg hd1, dif_pos hd2]; dsimp only; have := s.2.1 c'; omega
            · rw [dif_neg hd1, dif_neg hd2]; exact s.2.1 d
        · have hpair_mem : c' ∈ Finset.univ.erase c :=
            Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ c'⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c),
            ← Finset.add_sum_erase _ _ hpair_mem]
          have hsum := s.2.2
          rw [← Finset.add_sum_erase Finset.univ (fun x : Fin k => (s.1 x).val) (Finset.mem_univ c),
            ← Finset.add_sum_erase _ _ hpair_mem] at hsum
          have hrest : ∑ d ∈ (Finset.univ.erase c).erase c',
              ((if hd1 : d = c then (⟨1, by omega⟩ : Fin (n + 1))
                else if hd2 : d = c' then ⟨(s.1 c').val + (r - 1), by
                  have hpair := single_add_le_sum Finset.univ (fun x : Fin k => (s.1 x).val)
                    (Finset.mem_univ c) (Finset.mem_univ c') hne
                  have hsum2 := s.2.2
                  omega⟩
                else s.1 d).val) =
              ∑ d ∈ (Finset.univ.erase c).erase c', (s.1 d).val := by
            apply Finset.sum_congr rfl
            intro d hd
            have hd2 : d ≠ c' := (Finset.mem_erase.mp hd).1
            have hd1 : d ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
            rw [dif_neg hd1, dif_neg hd2]
          rw [hrest, dif_pos rfl, dif_neg hne.symm, dif_pos rfl]
          dsimp only
          omega⟩
    else s
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    dsimp only [f]
    rw [dif_pos hs, dif_pos rfl]
  · intro s₁ hs₁ s₂ hs₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
    apply Subtype.ext
    funext d
    apply Fin.ext
    by_cases hd1 : d = c
    · subst hd1; exact hs₁.trans hs₂.symm
    · have hval := congrArg (fun x : Comp n k => (x.1 d).val) heq
      dsimp only [f] at hval
      rw [dif_pos hs₁, dif_pos hs₂, dif_neg hd1, dif_neg hd1] at hval
      by_cases hd2 : d = c'
      · subst hd2
        rw [dif_pos rfl, dif_pos rfl] at hval
        dsimp only at hval
        omega
      · rw [dif_neg hd2, dif_neg hd2] at hval
        exact hval

private lemma card_comp_eq_one_eq {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (c : Fin k) :
    (Finset.univ.filter (fun s : Comp n k => (s.1 c).val = 1)).card =
      Fintype.card (Comp (n - 1) (k - 1)) := by
  let emb : Fin (k - 1) → Fin k := fun i =>
    if i.val < c.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
  have hemb_ne : ∀ i : Fin (k - 1), emb i ≠ c := by
    intro i h
    have hv := congrArg Fin.val h
    dsimp only [emb] at hv
    split_ifs at hv <;> dsimp only at hv <;> omega
  have hemb_inj : Function.Injective emb := by
    intro i j h
    have hv := congrArg Fin.val h
    dsimp only [emb] at hv
    split_ifs at hv <;> dsimp only at hv <;> exact Fin.ext (by omega)
  have hsum_emb : ∀ g : Fin k → ℕ,
      ∑ i : Fin (k - 1), g (emb i) + g c = ∑ d : Fin k, g d := by
    intro g
    rw [add_comm, ← Finset.add_sum_erase Finset.univ g (Finset.mem_univ c)]
    congr 1
    refine Finset.sum_bij (fun i _ => emb i) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i _; exact Finset.mem_erase.mpr ⟨hemb_ne i, Finset.mem_univ _⟩
    · intro i₁ _ i₂ _ h; exact hemb_inj h
    · intro d hd
      have hdc : d ≠ c := (Finset.mem_erase.mp hd).1
      have hdv : d.val ≠ c.val := fun h => hdc (Fin.ext h)
      by_cases hlt : d.val < c.val
      · refine ⟨⟨d.val, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
        dsimp only [emb]; rw [if_pos hlt]
      · refine ⟨⟨d.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
        dsimp only [emb]; rw [if_neg (by omega)]; dsimp only; omega
  rw [← Finset.card_univ]
  refine Finset.card_bij
    (fun s hs =>
      ⟨fun i : Fin (k - 1) =>
        ⟨(s.1 (emb i)).val, by
          have hc1 : (s.1 c).val = 1 := (Finset.mem_filter.mp hs).2
          have hpair := single_add_le_sum Finset.univ (fun x : Fin k => (s.1 x).val)
            (Finset.mem_univ (emb i)) (Finset.mem_univ c) (hemb_ne i)
          have hsum := s.2.2
          omega⟩,
        by
          constructor
          · intro i; exact s.2.1 (emb i)
          · have hc1 : (s.1 c).val = 1 := (Finset.mem_filter.mp hs).2
            have h1 := hsum_emb (fun d => (s.1 d).val)
            have hsum := s.2.2
            omega⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro s₁ hs₁ s₂ hs₂ heq
    have hc1 : (s₁.1 c).val = 1 := (Finset.mem_filter.mp hs₁).2
    have hc2 : (s₂.1 c).val = 1 := (Finset.mem_filter.mp hs₂).2
    apply Subtype.ext
    funext d
    apply Fin.ext
    by_cases hdc : d = c
    · subst hdc; exact hc1.trans hc2.symm
    · have hdv : d.val ≠ c.val := fun h => hdc (Fin.ext h)
      by_cases hlt : d.val < c.val
      · have hi := congrArg (fun x : Comp (n - 1) (k - 1) => (x.1 ⟨d.val, by omega⟩).val) heq
        have he : emb ⟨d.val, by omega⟩ = d := by
          apply Fin.ext; dsimp only [emb]; rw [if_pos hlt]
        simpa [he] using hi
      · have hi := congrArg (fun x : Comp (n - 1) (k - 1) => (x.1 ⟨d.val - 1, by omega⟩).val) heq
        have he : emb ⟨d.val - 1, by omega⟩ = d := by
          apply Fin.ext; dsimp only [emb]; rw [if_neg (by omega)]; dsimp only; omega
        simpa [he] using hi
  · intro t _
    let s : Comp n k :=
      ⟨fun d =>
        if h1 : d.val < c.val then ⟨(t.1 ⟨d.val, by omega⟩).val, by have := (t.1 ⟨d.val, by omega⟩).isLt; omega⟩
        else if h2 : d.val = c.val then ⟨1, by omega⟩
        else ⟨(t.1 ⟨d.val - 1, by omega⟩).val, by have := (t.1 ⟨d.val - 1, by omega⟩).isLt; omega⟩,
      by
        constructor
        · intro d
          by_cases h1 : d.val < c.val
          · rw [dif_pos h1]; exact t.2.1 _
          · by_cases h2 : d.val = c.val
            · rw [dif_neg h1, dif_pos h2]; exact le_rfl
            · rw [dif_neg h1, dif_neg h2]; exact t.2.1 _
        · have h1 := hsum_emb (fun d =>
            (if h1 : d.val < c.val then (⟨(t.1 ⟨d.val, by omega⟩).val, by have := (t.1 ⟨d.val, by omega⟩).isLt; omega⟩ : Fin (n + 1))
             else if h2 : d.val = c.val then ⟨1, by omega⟩
             else ⟨(t.1 ⟨d.val - 1, by omega⟩).val, by have := (t.1 ⟨d.val - 1, by omega⟩).isLt; omega⟩).val)
          rw [← h1]
          have hterms : ∀ i : Fin (k - 1),
              (if h1 : (emb i).val < c.val then (⟨(t.1 ⟨(emb i).val, by omega⟩).val, by have := (t.1 ⟨(emb i).val, by omega⟩).isLt; omega⟩ : Fin (n + 1))
               else if h2 : (emb i).val = c.val then ⟨1, by omega⟩
               else ⟨(t.1 ⟨(emb i).val - 1, by omega⟩).val, by have := (t.1 ⟨(emb i).val - 1, by omega⟩).isLt; omega⟩).val = (t.1 i).val := by
            intro i
            by_cases hi : i.val < c.val
            · have hei : (emb i).val = i.val := by dsimp only [emb]; rw [if_pos hi]
              rw [dif_pos (by omega)]
              dsimp only
              exact congrArg (fun x : Fin (k - 1) => (t.1 x).val) (Fin.ext hei)
            · have hei : (emb i).val = i.val + 1 := by dsimp only [emb]; rw [if_neg hi]
              rw [dif_neg (by omega), dif_neg (by omega)]
              dsimp only
              exact congrArg (fun x : Fin (k - 1) => (t.1 x).val) (Fin.ext (by omega))
          rw [Finset.sum_congr rfl (fun i _ => hterms i), t.2.2,
            dif_neg (lt_irrefl c.val), dif_pos rfl]
          dsimp only
          omega⟩
    have hs_mem : s ∈ Finset.univ.filter (fun s : Comp n k => (s.1 c).val = 1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, s]
      rw [dif_neg (lt_irrefl c.val), dif_pos rfl]
    refine ⟨s, hs_mem, ?_⟩
    apply Subtype.ext
    funext i
    apply Fin.ext
    dsimp only [s]
    by_cases hi : i.val < c.val
    · have hei : (emb i).val = i.val := by dsimp only [emb]; rw [if_pos hi]
      rw [dif_pos (by omega)]
      dsimp only
      exact congrArg (fun x : Fin (k - 1) => (t.1 x).val) (Fin.ext hei)
    · have hei : (emb i).val = i.val + 1 := by dsimp only [emb]; rw [if_neg hi]
      rw [dif_neg (by omega), dif_neg (by omega)]
      dsimp only
      exact congrArg (fun x : Fin (k - 1) => (t.1 x).val) (Fin.ext (by omega))

private lemma card_famSize_lt_bound (n m k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hm : 1 ≤ m) (hmn : m ≤ n) (c : Fin k) :
    (Finset.univ.filter (fun a : AttachmentChoices n => famSize hk hkn a c < m)).card * (n - 1) ≤
      k * m * (n - 1).factorial := by
  by_cases hk1 : k = 1
  · subst hk1
    have hempty : Finset.univ.filter (fun a : AttachmentChoices n => famSize hk hkn a c < m) = ∅ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_lt]
      have hsum := sum_famSize hk hkn a
      have h1 : famSize hk hkn a c = n := by
        rw [← hsum]
        have : Finset.univ = ({c} : Finset (Fin 1)) := by
          ext x; simp [Fin.ext_iff]; omega
        rw [this, Finset.sum_singleton]
      omega
    rw [hempty, Finset.card_empty, zero_mul]
    exact Nat.zero_le _
  · have hk2 : 2 ≤ k := by omega
    have hA_eq :
        (Finset.univ.filter (fun a : AttachmentChoices n => famSize hk hkn a c < m)).card =
          (Finset.univ.filter (fun s : Comp n k => (s.1 c).val < m)).card *
            ((k - 1).factorial * (n - k).factorial) := by
      let S := Finset.univ.filter (fun s : Comp n k => (s.1 c).val < m)
      have hmaps : ((Finset.univ.filter (fun a : AttachmentChoices n => famSize hk hkn a c < m)) : Set _).MapsTo
          (famSizeComp hk hkn) S := by
        intro a ha
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact ha
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      have hfib : ∀ s ∈ S,
          ((Finset.univ.filter (fun a : AttachmentChoices n => famSize hk hkn a c < m)).filter
            (fun a => famSizeComp hk hkn a = s)).card =
          (k - 1).factorial * (n - k).factorial := by
        intro s hs
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        have hfeq :
            (Finset.univ.filter (fun a : AttachmentChoices n => famSize hk hkn a c < m)).filter
              (fun a => famSizeComp hk hkn a = s) =
            Finset.univ.filter (fun a : AttachmentChoices n => famSizeComp hk hkn a = s) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
          intro h
          have := congrArg (fun x : Comp n k => (x.1 c).val) h
          exact this.symm ▸ hs
        rw [hfeq]
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkn
        subst hd
        simpa [Nat.add_sub_cancel_left] using card_famSizeComp_eq k hk d s
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
    have hS_le :
        (Finset.univ.filter (fun s : Comp n k => (s.1 c).val < m)).card ≤
          m * Fintype.card (Comp (n - 1) (k - 1)) := by
      let S := Finset.univ.filter (fun s : Comp n k => (s.1 c).val < m)
      have hmaps : (S : Set _).MapsTo (fun s : Comp n k => (s.1 c).val) (Finset.range m) := by
        intro s hs
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hs ⊢
        exact hs
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      have hle_term : ∀ r ∈ Finset.range m,
          (S.filter (fun s => (s.1 c).val = r)).card ≤ Fintype.card (Comp (n - 1) (k - 1)) := by
        intro r hr
        by_cases hr0 : r = 0
        · subst hr0
          have hempty : S.filter (fun s => (s.1 c).val = 0) = ∅ := by
            ext s
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
            rintro ⟨_, h0⟩
            have := s.2.1 c
            omega
          rw [hempty, Finset.card_empty]
          exact Nat.zero_le _
        · have hfeq : S.filter (fun s => (s.1 c).val = r) =
              Finset.univ.filter (fun s : Comp n k => (s.1 c).val = r) := by
            ext s
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
            intro h
            rw [h]
            exact Finset.mem_range.mp hr
          rw [hfeq, ← card_comp_eq_one_eq hk2 hkn c]
          exact card_comp_eq_r_le_one hk2 hkn c r (by omega)
      calc
        ∑ r ∈ Finset.range m, (S.filter (fun s => (s.1 c).val = r)).card
            ≤ ∑ _r ∈ Finset.range m, Fintype.card (Comp (n - 1) (k - 1)) :=
              Finset.sum_le_sum hle_term
        _ = m * Fintype.card (Comp (n - 1) (k - 1)) := by simp
    have hmul_sub := card_comp_mul (k - 1) (by omega) (n - 1) (by omega)
    have hsub_eq : (n - 1) - (k - 1) = n - k := by omega
    have hk_fac : (k - 1).factorial = (k - 1) * (k - 1 - 1).factorial := by
      cases h : k - 1 with
      | zero => omega
      | succ t => simp [Nat.factorial_succ]
    have hn_fac : (n - 1).factorial = (n - 1) * (n - 1 - 1).factorial := by
      cases h : n - 1 with
      | zero => omega
      | succ t => simp [Nat.factorial_succ]
    rw [hsub_eq] at hmul_sub
    have hcomp_prod :
        Fintype.card (Comp (n - 1) (k - 1)) * ((k - 1).factorial * (n - k).factorial) =
          (k - 1) * (n - 1 - 1).factorial := by
      calc
        Fintype.card (Comp (n - 1) (k - 1)) * ((k - 1).factorial * (n - k).factorial)
            = (k - 1) * (Fintype.card (Comp (n - 1) (k - 1)) *
                ((k - 1 - 1).factorial * (n - k).factorial)) := by
              rw [hk_fac]; ring
        _ = (k - 1) * (n - 1 - 1).factorial := by rw [hmul_sub]
    calc
      (Finset.univ.filter (fun a : AttachmentChoices n => famSize hk hkn a c < m)).card * (n - 1)
          = (Finset.univ.filter (fun s : Comp n k => (s.1 c).val < m)).card *
              ((k - 1).factorial * (n - k).factorial) * (n - 1) := by rw [hA_eq]
      _ ≤ (m * Fintype.card (Comp (n - 1) (k - 1))) *
              ((k - 1).factorial * (n - k).factorial) * (n - 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hS_le)
      _ = m * (Fintype.card (Comp (n - 1) (k - 1)) *
              ((k - 1).factorial * (n - k).factorial)) * (n - 1) := by ring
      _ = m * ((k - 1) * (n - 1 - 1).factorial) * (n - 1) := by rw [hcomp_prod]
      _ = (k - 1) * m * ((n - 1) * (n - 1 - 1).factorial) := by ring
      _ = (k - 1) * m * (n - 1).factorial := by rw [← hn_fac]
      _ ≤ k * m * (n - 1).factorial :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le k 1))

private lemma card_badPart_bound (n m k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    (Finset.univ.filter (fun w : AttachmentChoices n × AttachmentChoices n =>
      ¬ ((∀ c : Fin k, m ≤ famSize hk hkn w.1 c) ∧
         (∀ c : Fin k, m ≤ famSize hk hkn w.2 c)))).card * (n - 1) ≤
      2 * k ^ 2 * m * Fintype.card (AttachmentChoices n × AttachmentChoices n) := by
  let badSingle := Finset.univ.filter (fun a : AttachmentChoices n =>
    ¬ ∀ c : Fin k, m ≤ famSize hk hkn a c)
  have hsingle : badSingle.card * (n - 1) ≤ k ^ 2 * m * (n - 1).factorial := by
    have hsub : badSingle ⊆
        (Finset.univ : Finset (Fin k)).biUnion (fun c =>
          Finset.univ.filter (fun a : AttachmentChoices n => famSize hk hkn a c < m)) := by
      intro a ha
      simp only [badSingle, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at ha
      obtain ⟨c, hc⟩ := ha
      exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c,
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, hc⟩⟩
    calc
      badSingle.card * (n - 1)
          ≤ ((Finset.univ : Finset (Fin k)).biUnion (fun c =>
              Finset.univ.filter (fun a : AttachmentChoices n => famSize hk hkn a c < m))).card * (n - 1) :=
            Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ ≤ (∑ c : Fin k, (Finset.univ.filter (fun a : AttachmentChoices n =>
              famSize hk hkn a c < m)).card) * (n - 1) :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ c : Fin k, (Finset.univ.filter (fun a : AttachmentChoices n =>
              famSize hk hkn a c < m)).card * (n - 1) := Finset.sum_mul _ _ _
      _ ≤ ∑ _c : Fin k, k * m * (n - 1).factorial :=
            Finset.sum_le_sum (fun c _ => card_famSize_lt_bound n m k hn hk hkn hm hmn c)
      _ = k * (k * m * (n - 1).factorial) := by simp
      _ = k ^ 2 * m * (n - 1).factorial := by ring
  let leftBad := Finset.univ.filter (fun w : AttachmentChoices n × AttachmentChoices n =>
    ¬ ∀ c : Fin k, m ≤ famSize hk hkn w.1 c)
  let rightBad := Finset.univ.filter (fun w : AttachmentChoices n × AttachmentChoices n =>
    ¬ ∀ c : Fin k, m ≤ famSize hk hkn w.2 c)
  have hsub2 : Finset.univ.filter (fun w : AttachmentChoices n × AttachmentChoices n =>
      ¬ ((∀ c : Fin k, m ≤ famSize hk hkn w.1 c) ∧
         (∀ c : Fin k, m ≤ famSize hk hkn w.2 c))) ⊆ leftBad ∪ rightBad := by
    intro w hw
    simp only [leftBad, rightBad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hw ⊢
    tauto
  have hleft : leftBad.card = badSingle.card * Fintype.card (AttachmentChoices n) := by
    have heq : leftBad = badSingle ×ˢ (Finset.univ : Finset (AttachmentChoices n)) := by
      ext ⟨a, b⟩; simp [leftBad, badSingle]
    rw [heq, Finset.card_product, Finset.card_univ]
  have hright : rightBad.card = Fintype.card (AttachmentChoices n) * badSingle.card := by
    have heq : rightBad = (Finset.univ : Finset (AttachmentChoices n)) ×ˢ badSingle := by
      ext ⟨a, b⟩; simp [rightBad, badSingle]
    rw [heq, Finset.card_product, Finset.card_univ]
  have hcardN : Fintype.card (AttachmentChoices n) = (n - 1).factorial :=
    card_attachmentChoices n (by omega)
  calc
    (Finset.univ.filter (fun w : AttachmentChoices n × AttachmentChoices n =>
      ¬ ((∀ c : Fin k, m ≤ famSize hk hkn w.1 c) ∧
         (∀ c : Fin k, m ≤ famSize hk hkn w.2 c)))).card * (n - 1)
        ≤ (leftBad ∪ rightBad).card * (n - 1) :=
          Nat.mul_le_mul_right _ (Finset.card_le_card hsub2)
    _ ≤ (leftBad.card + rightBad.card) * (n - 1) :=
          Nat.mul_le_mul_right _ (Finset.card_union_le leftBad rightBad)
    _ = 2 * (badSingle.card * (n - 1)) * Fintype.card (AttachmentChoices n) := by
          rw [hleft, hright]; ring
    _ ≤ 2 * (k ^ 2 * m * (n - 1).factorial) * Fintype.card (AttachmentChoices n) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hsingle)
    _ = 2 * k ^ 2 * m * Fintype.card (AttachmentChoices n × AttachmentChoices n) := by
          rw [Fintype.card_prod, hcardN]; ring

/-! ### Section 3: Fiber bijection, subtree preservation, and good-partition bound -/

private abbrev ValidLabel (n k : ℕ) :=
  { L : Fin n → Fin k // ∀ (v : Fin n) (hv : v.val < k), L v = ⟨v.val, hv⟩ }

private def seedLabel {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (a : AttachmentChoices n) :
    ValidLabel n k :=
  ⟨seed hk hkn a, fun v hv => seed_of_lt hk hkn a v hv⟩

private lemma seed_eq_iff {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (a : AttachmentChoices n) (L : ValidLabel n k) :
    seed hk hkn a = L.1 ↔
      ∀ i : Fin (n - 1), k ≤ i.val + 1 →
        L.1 ⟨(a i).val, by omega⟩ = L.1 ⟨i.val + 1, by omega⟩ := by
  constructor
  · intro h i hi
    rw [← h]
    apply Fin.ext
    dsimp only [seed]
    rw [seedVal_of_ge k a hi (by omega) (by omega)]
    have hidx : (⟨i.val + 1 - 1, by omega⟩ : Fin (n - 1)) = i := Fin.ext (by omega)
    rw [hidx]
  · intro hall
    funext v
    have hval : ∀ t : ℕ, ∀ ht : t < n, seed hk hkn a ⟨t, ht⟩ = L.1 ⟨t, ht⟩ := by
      intro t
      induction t using Nat.strong_induction_on with
      | h t ih =>
        intro ht
        by_cases htk : t < k
        · rw [seed_of_lt hk hkn a ⟨t, ht⟩ htk, L.2 ⟨t, ht⟩ htk]
        · have ht0 : 0 < t := by omega
          have hi : k ≤ (t - 1) + 1 := by omega
          have hstep : seed hk hkn a ⟨t, ht⟩ =
              seed hk hkn a ⟨(a ⟨t - 1, by omega⟩).val, by omega⟩ := by
            apply Fin.ext
            dsimp only [seed]
            exact seedVal_of_ge k a (by omega) ht ht0
          have hp_lt : (a ⟨t - 1, by omega⟩).val < t := by
            have := (a ⟨t - 1, by omega⟩).isLt
            omega
          rw [hstep, ih _ hp_lt (by omega)]
          have h1 := hall ⟨t - 1, by omega⟩ hi
          have hteq : (⟨(t - 1) + 1, by omega⟩ : Fin n) = ⟨t, ht⟩ := Fin.ext (by omega)
          rwa [hteq] at h1
    exact hval v.val v.isLt

private noncomputable def famSet {n k : ℕ} (L : ValidLabel n k) (c : Fin k) : Finset (Fin n) :=
  Finset.univ.filter (fun v : Fin n => L.1 v = c)

private noncomputable def famCard {n k : ℕ} (L : ValidLabel n k) (c : Fin k) : ℕ :=
  (famSet L c).card

private noncomputable def famIso {n k : ℕ} (L : ValidLabel n k) (c : Fin k) :
    Fin (famCard L c) ≃o famSet L c :=
  (famSet L c).orderIsoOfFin rfl

private noncomputable def famEmb {n k : ℕ} (L : ValidLabel n k) (c : Fin k) :
    Fin (famCard L c) ↪o Fin n :=
  (famSet L c).orderEmbOfFin rfl

private lemma famEmb_mem {n k : ℕ} (L : ValidLabel n k) (c : Fin k) (r : Fin (famCard L c)) :
    L.1 (famEmb L c r) = c := by
  have h := Finset.orderEmbOfFin_mem (famSet L c) rfl r
  exact (Finset.mem_filter.mp h).2

private lemma famCard_pos {n k : ℕ} (hkn : k ≤ n) (L : ValidLabel n k) (c : Fin k) :
    1 ≤ famCard L c := by
  unfold famCard famSet
  apply Finset.card_pos.mpr
  refine ⟨⟨c.val, by omega⟩, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact L.2 ⟨c.val, by omega⟩ c.isLt

private noncomputable def locIdx {n k : ℕ} (L : ValidLabel n k) (v : Fin n) :
    Fin (famCard L (L.1 v)) :=
  (famIso L (L.1 v)).symm ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩

private lemma famEmb_locIdx {n k : ℕ} (L : ValidLabel n k) (v : Fin n) :
    famEmb L (L.1 v) (locIdx L v) = v := by
  have h := (famIso L (L.1 v)).apply_symm_apply
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
  exact congrArg Subtype.val h

private lemma locIdx_val_eq {n k : ℕ} (L : ValidLabel n k) (c : Fin k) (v : Fin n)
    (hv : L.1 v = c) :
    (locIdx L v).val =
      ((famIso L c).symm ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩).val := by
  subst hv
  rfl

private lemma locIdx_famEmb_val {n k : ℕ} (L : ValidLabel n k) (c : Fin k)
    (r : Fin (famCard L c)) :
    (locIdx L (famEmb L c r)).val = r.val := by
  rw [locIdx_val_eq L c (famEmb L c r) (famEmb_mem L c r)]
  have h := (famIso L c).symm_apply_apply r
  have hsub : (⟨famEmb L c r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, famEmb_mem L c r⟩⟩ : famSet L c) =
      famIso L c r := Subtype.ext rfl
  rw [hsub, h]

private lemma famEmb_zero {n k : ℕ} (hkn : k ≤ n) (L : ValidLabel n k) (c : Fin k) :
    famEmb L c ⟨0, famCard_pos hkn L c⟩ = ⟨c.val, by omega⟩ := by
  let v₀ : Fin n := ⟨c.val, by omega⟩
  have hv₀ : L.1 v₀ = c := L.2 v₀ c.isLt
  let r : Fin (famCard L c) :=
    (famIso L c).symm ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀⟩⟩
  have hfr : famEmb L c r = v₀ :=
    congrArg Subtype.val ((famIso L c).apply_symm_apply _)
  have hr0 : r = ⟨0, famCard_pos hkn L c⟩ := by
    apply Fin.ext
    by_contra hne
    have hlt : (⟨0, famCard_pos hkn L c⟩ : Fin (famCard L c)) < r := by
      change 0 < r.val; omega
    have hlt' : famEmb L c ⟨0, famCard_pos hkn L c⟩ < famEmb L c r :=
      (famEmb L c).lt_iff_lt.mpr hlt
    rw [hfr] at hlt'
    have hw_lt : (famEmb L c ⟨0, famCard_pos hkn L c⟩).val < k := by
      have : (famEmb L c ⟨0, famCard_pos hkn L c⟩).val < c.val := hlt'
      omega
    have h1 := L.2 (famEmb L c ⟨0, famCard_pos hkn L c⟩) hw_lt
    have h2 := famEmb_mem L c ⟨0, famCard_pos hkn L c⟩
    have hv : (famEmb L c ⟨0, famCard_pos hkn L c⟩).val = c.val :=
      congrArg Fin.val (h1.symm.trans h2)
    have : (famEmb L c ⟨0, famCard_pos hkn L c⟩).val < c.val := hlt'
    omega
  rw [← hr0, hfr]

private lemma famEmb_succ_ge_k {n k : ℕ} (hkn : k ≤ n) (L : ValidLabel n k) (c : Fin k)
    (r : Fin (famCard L c)) (hr : 0 < r.val) :
    k ≤ (famEmb L c r).val := by
  by_contra hlt
  have h1 := L.2 (famEmb L c r) (by omega)
  have h2 := famEmb_mem L c r
  have hv : famEmb L c r = ⟨c.val, by omega⟩ := Fin.ext (congrArg Fin.val (h1.symm.trans h2))
  rw [← famEmb_zero hkn L c] at hv
  have hreq : r = ⟨0, famCard_pos hkn L c⟩ := (famEmb L c).injective hv
  have := congrArg Fin.val hreq
  omega

private lemma locIdx_pos_of_ge_k {n k : ℕ} (hkn : k ≤ n) (L : ValidLabel n k)
    (v : Fin n) (hv : k ≤ v.val) :
    0 < (locIdx L v).val := by
  by_contra h0
  have hreq : locIdx L v = ⟨0, famCard_pos hkn L (L.1 v)⟩ := Fin.ext (by omega)
  have heq := famEmb_locIdx L v
  rw [hreq, famEmb_zero hkn L (L.1 v)] at heq
  have hval := congrArg Fin.val heq
  have := (L.1 v).isLt
  omega

private lemma locIdx_val_lt_of_lt {n k : ℕ} (L : ValidLabel n k) {u v : Fin n}
    (huv : u < v) (hL : L.1 u = L.1 v) :
    (locIdx L u).val < (locIdx L v).val := by
  let c := L.1 v
  rw [locIdx_val_eq L c u hL, locIdx_val_eq L c v rfl]
  have hlt : (⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hL⟩⟩ : famSet L c) <
      ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩ := huv
  exact ((famIso L c).symm.lt_iff_lt).mpr hlt

private lemma famEmb_val_congr {n k : ℕ} {L : ValidLabel n k}
    {c₁ c₂ : Fin k} (hc : c₁ = c₂)
    {r₁ : Fin (famCard L c₁)} {r₂ : Fin (famCard L c₂)} (hr : r₁.val = r₂.val) :
    (famEmb L c₁ r₁).val = (famEmb L c₂ r₂).val := by
  subst hc
  have : r₁ = r₂ := Fin.ext hr
  subst this
  rfl

private lemma small_val_congr {m k : ℕ} (small : Fin k → AttachmentChoices m)
    {c₁ c₂ : Fin k} (hc : c₁ = c₂) {r₁ r₂ : Fin (m - 1)} (hr : r₁.val = r₂.val) :
    (small c₁ r₁).val = (small c₂ r₂).val := by
  subst hc
  have : r₁ = r₂ := Fin.ext hr
  subst this
  rfl

private lemma tail_val_congr {n m k : ℕ} {L : ValidLabel n k}
    (tail : (c : Fin k) → (j : Fin (famCard L c - m)) → Fin (m + j.val))
    {c₁ c₂ : Fin k} (hc : c₁ = c₂)
    {j₁ : Fin (famCard L c₁ - m)} {j₂ : Fin (famCard L c₂ - m)} (hj : j₁.val = j₂.val) :
    (tail c₁ j₁).val = (tail c₂ j₂).val := by
  subst hc
  have : j₁ = j₂ := Fin.ext hj
  subst this
  rfl

private abbrev Rest (n m k : ℕ) (L : ValidLabel n k) :=
  AttachmentChoices k × ((c : Fin k) → (j : Fin (famCard L c - m)) → Fin (m + j.val))

private noncomputable def fiberEquiv {n m k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hm : 1 ≤ m)
    (L : ValidLabel n k) (hgood : ∀ c : Fin k, m ≤ famCard L c) :
    { a : AttachmentChoices n // seed hk hkn a = L.1 } ≃
      (Fin k → AttachmentChoices m) × Rest n m k L where
  toFun a :=
    (fun c r =>
      let v : Fin n := famEmb L c ⟨r.val + 1, by have := hgood c; omega⟩
      have hv_ge : k ≤ v.val := famEmb_succ_ge_k hkn L c ⟨r.val + 1, by have := hgood c; omega⟩ (by omega)
      let i : Fin (n - 1) := ⟨v.val - 1, by omega⟩
      let p : Fin n := ⟨(a.1 i).val, by have := v.isLt; have := (a.1 i).isLt; dsimp only [i] at this; omega⟩
      have hp_lt : p < v := by
        change (a.1 i).val < v.val
        have := (a.1 i).isLt
        dsimp only [i] at this ⊢
        omega
      have hpL : L.1 p = L.1 v := by
        have h1 := (seed_eq_iff hk hkn a.1 L).mp a.2 i (by dsimp [i]; omega)
        have hveq : (⟨i.val + 1, by omega⟩ : Fin n) = v := Fin.ext (by dsimp [i]; omega)
        rwa [hveq] at h1
      have hidx_lt : (locIdx L p).val < (locIdx L v).val := locIdx_val_lt_of_lt L hp_lt hpL
      have hidx_v : (locIdx L v).val = r.val + 1 := locIdx_famEmb_val L c ⟨r.val + 1, by have := hgood c; omega⟩
      ⟨(locIdx L p).val, by omega⟩,
    (fun i => a.1 ⟨i.val, by omega⟩,
     fun c j =>
      let v : Fin n := famEmb L c ⟨m + j.val, by have := hgood c; omega⟩
      have hv_ge : k ≤ v.val := famEmb_succ_ge_k hkn L c ⟨m + j.val, by have := hgood c; omega⟩ (by omega)
      let i : Fin (n - 1) := ⟨v.val - 1, by omega⟩
      let p : Fin n := ⟨(a.1 i).val, by have := v.isLt; have := (a.1 i).isLt; dsimp only [i] at this; omega⟩
      have hp_lt : p < v := by
        change (a.1 i).val < v.val
        have := (a.1 i).isLt
        dsimp only [i] at this ⊢
        omega
      have hpL : L.1 p = L.1 v := by
        have h1 := (seed_eq_iff hk hkn a.1 L).mp a.2 i (by dsimp [i]; omega)
        have hveq : (⟨i.val + 1, by omega⟩ : Fin n) = v := Fin.ext (by dsimp [i]; omega)
        rwa [hveq] at h1
      have hidx_lt : (locIdx L p).val < (locIdx L v).val := locIdx_val_lt_of_lt L hp_lt hpL
      have hidx_v : (locIdx L v).val = m + j.val := locIdx_famEmb_val L c ⟨m + j.val, by have := hgood c; omega⟩
      ⟨(locIdx L p).val, by omega⟩))
  invFun q :=
    ⟨fun i =>
      if hlt : i.val + 1 < k then
        q.2.1 ⟨i.val, by omega⟩
      else
        let v : Fin n := ⟨i.val + 1, by omega⟩
        let c : Fin k := L.1 v
        let idx : Fin (famCard L c) := locIdx L v
        have hpos : 0 < idx.val := locIdx_pos_of_ge_k hkn L v (by dsimp [v]; omega)
        if hidx : idx.val < m then
          let t : Fin ((idx.val - 1) + 1) := q.1 c ⟨idx.val - 1, by omega⟩
          let r' : Fin (famCard L c) := ⟨t.val, by have := t.isLt; have := idx.isLt; omega⟩
          let p : Fin n := famEmb L c r'
          have hp_lt : p.val < i.val + 1 := by
            have h1 : p < famEmb L c idx := (famEmb L c).lt_iff_lt.mpr (by
              change t.val < idx.val
              have := t.isLt
              omega)
            rw [famEmb_locIdx L v] at h1
            exact h1
          ⟨p.val, hp_lt⟩
        else
          let t : Fin (m + (idx.val - m)) := q.2.2 c ⟨idx.val - m, by omega⟩
          let r' : Fin (famCard L c) := ⟨t.val, by have := t.isLt; have := idx.isLt; omega⟩
          let p : Fin n := famEmb L c r'
          have hp_lt : p.val < i.val + 1 := by
            have h1 : p < famEmb L c idx := (famEmb L c).lt_iff_lt.mpr (by
              change t.val < idx.val
              have := t.isLt
              omega)
            rw [famEmb_locIdx L v] at h1
            exact h1
          ⟨p.val, hp_lt⟩,
    by
      rw [seed_eq_iff hk hkn _ L]
      intro i hi
      dsimp only
      rw [dif_neg (by omega)]
      by_cases hidx : (locIdx L ⟨i.val + 1, by omega⟩).val < m
      · rw [dif_pos hidx]; exact famEmb_mem L (L.1 ⟨i.val + 1, by omega⟩) _
      · rw [dif_neg hidx]; exact famEmb_mem L (L.1 ⟨i.val + 1, by omega⟩) _⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    dsimp only
    by_cases hlt : i.val + 1 < k
    · rw [dif_pos hlt]
    · rw [dif_neg hlt]
      let v : Fin n := ⟨i.val + 1, by omega⟩
      let c : Fin k := L.1 v
      let idx : Fin (famCard L c) := locIdx L v
      have hpos : 0 < idx.val := locIdx_pos_of_ge_k hkn L v (by dsimp [v]; omega)
      have hpL : L.1 ⟨(a.1 i).val, by omega⟩ = c := by
        exact (seed_eq_iff hk hkn a.1 L).mp a.2 i (by omega)
      by_cases hidx : idx.val < m
      · rw [dif_pos hidx]
        dsimp only
        have hv_eq : famEmb L c ⟨idx.val - 1 + 1, by have := hgood c; omega⟩ = v := by
          have hr : (⟨idx.val - 1 + 1, by have := hgood c; omega⟩ : Fin (famCard L c)) = idx :=
            Fin.ext (by omega)
          rw [hr, famEmb_locIdx L v]
        have hi_eq : (⟨(famEmb L c ⟨idx.val - 1 + 1, by have := hgood c; omega⟩).val - 1,
            by omega⟩ : Fin (n - 1)) = i := by
          apply Fin.ext
          rw [hv_eq]
          dsimp only [v]
          omega
        have ha_eq : (⟨(a.1 ⟨(famEmb L c ⟨idx.val - 1 + 1, by have := hgood c; omega⟩).val - 1,
            by omega⟩).val, by omega⟩ : Fin n) = ⟨(a.1 i).val, by omega⟩ := by
          apply Fin.ext
          exact congrArg (fun j : Fin (n - 1) => (a.1 j).val) hi_eq
        have hr_eq : (locIdx L ⟨(a.1 ⟨(famEmb L c ⟨idx.val - 1 + 1, by have := hgood c; omega⟩).val - 1,
            by omega⟩).val, by omega⟩).val = (locIdx L ⟨(a.1 i).val, by omega⟩).val := by
          rw [ha_eq]
        have hcard_eq : famCard L (L.1 ⟨(a.1 i).val, by omega⟩) = famCard L c :=
          congrArg (famCard L) hpL
        have hr1_lt : (locIdx L ⟨(a.1 ⟨(famEmb L c ⟨idx.val - 1 + 1, by have := hgood c; omega⟩).val - 1,
            by omega⟩).val, by omega⟩).val < famCard L c := by
          rw [hr_eq, ← hcard_eq]
          exact (locIdx L ⟨(a.1 i).val, by omega⟩).isLt
        have hstep := famEmb_val_congr (L := L) hpL.symm
          (r₁ := ⟨(locIdx L ⟨(a.1 ⟨(famEmb L c ⟨idx.val - 1 + 1, by have := hgood c; omega⟩).val - 1,
            by omega⟩).val, by omega⟩).val, hr1_lt⟩)
          (r₂ := locIdx L ⟨(a.1 i).val, by omega⟩) hr_eq
        rw [hstep, famEmb_locIdx L ⟨(a.1 i).val, by omega⟩]
      · rw [dif_neg hidx]
        dsimp only
        have hv_eq : famEmb L c ⟨m + (idx.val - m), by have := hgood c; omega⟩ = v := by
          have hr : (⟨m + (idx.val - m), by have := hgood c; omega⟩ : Fin (famCard L c)) = idx :=
            Fin.ext (by omega)
          rw [hr, famEmb_locIdx L v]
        have hi_eq : (⟨(famEmb L c ⟨m + (idx.val - m), by have := hgood c; omega⟩).val - 1,
            by omega⟩ : Fin (n - 1)) = i := by
          apply Fin.ext
          rw [hv_eq]
          dsimp only [v]
          omega
        have ha_eq : (⟨(a.1 ⟨(famEmb L c ⟨m + (idx.val - m), by have := hgood c; omega⟩).val - 1,
            by omega⟩).val, by omega⟩ : Fin n) = ⟨(a.1 i).val, by omega⟩ := by
          apply Fin.ext
          exact congrArg (fun j : Fin (n - 1) => (a.1 j).val) hi_eq
        have hr_eq : (locIdx L ⟨(a.1 ⟨(famEmb L c ⟨m + (idx.val - m), by have := hgood c; omega⟩).val - 1,
            by omega⟩).val, by omega⟩).val = (locIdx L ⟨(a.1 i).val, by omega⟩).val := by
          rw [ha_eq]
        have hcard_eq : famCard L (L.1 ⟨(a.1 i).val, by omega⟩) = famCard L c :=
          congrArg (famCard L) hpL
        have hr1_lt : (locIdx L ⟨(a.1 ⟨(famEmb L c ⟨m + (idx.val - m), by have := hgood c; omega⟩).val - 1,
            by omega⟩).val, by omega⟩).val < famCard L c := by
          rw [hr_eq, ← hcard_eq]
          exact (locIdx L ⟨(a.1 i).val, by omega⟩).isLt
        have hstep := famEmb_val_congr (L := L) hpL.symm
          (r₁ := ⟨(locIdx L ⟨(a.1 ⟨(famEmb L c ⟨m + (idx.val - m), by have := hgood c; omega⟩).val - 1,
            by omega⟩).val, by omega⟩).val, hr1_lt⟩)
          (r₂ := locIdx L ⟨(a.1 i).val, by omega⟩) hr_eq
        rw [hstep, famEmb_locIdx L ⟨(a.1 i).val, by omega⟩]
  right_inv q := by
    rcases q with ⟨small, head, tail⟩
    apply Prod.ext
    · funext c r
      apply Fin.ext
      dsimp only
      let v : Fin n := famEmb L c ⟨r.val + 1, by have := hgood c; omega⟩
      have hv_ge : k ≤ v.val := famEmb_succ_ge_k hkn L c ⟨r.val + 1, by have := hgood c; omega⟩ (by omega)
      have hv_eq : (⟨v.val - 1 + 1, by omega⟩ : Fin n) = v := Fin.ext (by omega)
      have hidx_v : (locIdx L ⟨v.val - 1 + 1, by omega⟩).val = r.val + 1 := by
        rw [hv_eq]
        exact locIdx_famEmb_val L c ⟨r.val + 1, by have := hgood c; omega⟩
      have hL_v : L.1 ⟨v.val - 1 + 1, by omega⟩ = c := by
        rw [hv_eq]
        exact famEmb_mem L c _
      rw [dif_neg (by omega), dif_pos (by rw [hidx_v]; omega)]
      dsimp only
      have hsmall_eq :
          (small (L.1 ⟨v.val - 1 + 1, by omega⟩)
            ⟨(locIdx L ⟨v.val - 1 + 1, by omega⟩).val - 1, by omega⟩).val =
          (small c r).val :=
        small_val_congr small hL_v (by rw [hidx_v]; omega)
      have hp_eq :
          (⟨(famEmb L (L.1 ⟨v.val - 1 + 1, by omega⟩)
              ⟨(small (L.1 ⟨v.val - 1 + 1, by omega⟩)
                ⟨(locIdx L ⟨v.val - 1 + 1, by omega⟩).val - 1, by omega⟩).val,
                by have := hgood (L.1 ⟨v.val - 1 + 1, by omega⟩); have := (small (L.1 ⟨v.val - 1 + 1, by omega⟩) ⟨(locIdx L ⟨v.val - 1 + 1, by omega⟩).val - 1, by omega⟩).isLt; omega⟩).val,
            by omega⟩ : Fin n) =
          famEmb L c ⟨(small c r).val, by have := (small c r).isLt; have := hgood c; omega⟩ := by
        apply Fin.ext
        exact famEmb_val_congr (L := L) hL_v hsmall_eq
      rw [hp_eq, locIdx_famEmb_val L c]
    · apply Prod.ext
      · funext i
        apply Fin.ext
        dsimp only
        rw [dif_pos (by omega)]
      · funext c j
        apply Fin.ext
        dsimp only
        let v : Fin n := famEmb L c ⟨m + j.val, by have := hgood c; omega⟩
        have hv_ge : k ≤ v.val := famEmb_succ_ge_k hkn L c ⟨m + j.val, by have := hgood c; omega⟩ (by omega)
        have hv_eq : (⟨v.val - 1 + 1, by omega⟩ : Fin n) = v := Fin.ext (by omega)
        have hidx_v : (locIdx L ⟨v.val - 1 + 1, by omega⟩).val = m + j.val := by
          rw [hv_eq]
          exact locIdx_famEmb_val L c ⟨m + j.val, by have := hgood c; omega⟩
        have hL_v : L.1 ⟨v.val - 1 + 1, by omega⟩ = c := by
          rw [hv_eq]
          exact famEmb_mem L c _
        rw [dif_neg (by omega), dif_neg (by rw [hidx_v]; omega)]
        dsimp only
        have htail_eq :
            (tail (L.1 ⟨v.val - 1 + 1, by omega⟩)
              ⟨(locIdx L ⟨v.val - 1 + 1, by omega⟩).val - m, by omega⟩).val =
            (tail c j).val :=
          tail_val_congr tail hL_v (by rw [hidx_v]; omega)
        have hp_eq :
            (⟨(famEmb L (L.1 ⟨v.val - 1 + 1, by omega⟩)
                ⟨(tail (L.1 ⟨v.val - 1 + 1, by omega⟩)
                  ⟨(locIdx L ⟨v.val - 1 + 1, by omega⟩).val - m, by omega⟩).val,
                  by have := (locIdx L ⟨v.val - 1 + 1, by omega⟩).isLt; have := (tail (L.1 ⟨v.val - 1 + 1, by omega⟩) ⟨(locIdx L ⟨v.val - 1 + 1, by omega⟩).val - m, by omega⟩).isLt; omega⟩).val,
              by omega⟩ : Fin n) =
            famEmb L c ⟨(tail c j).val, by have := (tail c j).isLt; have := hgood c; omega⟩ := by
          apply Fin.ext
          exact famEmb_val_congr (L := L) hL_v htail_eq
        rw [hp_eq, locIdx_famEmb_val L c]

private noncomputable def famPrefixEmb {n m k : ℕ} (L : ValidLabel n k)
    (hgood : ∀ c : Fin k, m ≤ famCard L c) (c : Fin k) : Fin m ↪ Fin n :=
  ⟨fun r => famEmb L c ⟨r.val, by have := hgood c; omega⟩,
   fun r₁ r₂ h => Fin.ext (congrArg Fin.val ((famEmb L c).injective h))⟩

private lemma childOf_proj_iff {n m k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hm : 1 ≤ m)
    (L : ValidLabel n k) (hgood : ∀ c : Fin k, m ≤ famCard L c)
    (a : { a : AttachmentChoices n // seed hk hkn a = L.1 }) (c : Fin k) (u v : Fin m) :
    ChildOf ((fiberEquiv hk hkn hm L hgood a).1 c) u v ↔
      ChildOf a.1 (famPrefixEmb L hgood c u) (famPrefixEmb L hgood c v) := by
  let emb := famPrefixEmb L hgood c
  constructor
  · rintro ⟨r, hur, hvr⟩
    have hv_ge : k ≤ (emb u).val := by
      dsimp only [emb, famPrefixEmb]
      exact famEmb_succ_ge_k hkn L c ⟨u.val, by have := hgood c; omega⟩ (by omega)
    let i : Fin (n - 1) := ⟨(emb u).val - 1, by omega⟩
    refine ⟨i, by dsimp [i]; omega, ?_⟩
    have hr_eq : (⟨r.val + 1, by have := hgood c; omega⟩ : Fin (famCard L c)) =
        ⟨u.val, by have := hgood c; omega⟩ := Fin.ext hur.symm
    have hi_eq : (⟨(famEmb L c ⟨r.val + 1, by have := hgood c; omega⟩).val - 1,
        by omega⟩ : Fin (n - 1)) = i := by
      apply Fin.ext
      rw [hr_eq]
      rfl
    have hpL : L.1 ⟨(a.1 i).val, by omega⟩ = c := by
      have h1 := (seed_eq_iff hk hkn a.1 L).mp a.2 i (by dsimp [i]; omega)
      have hveq : (⟨i.val + 1, by omega⟩ : Fin n) = emb u := Fin.ext (by dsimp [i]; omega)
      rw [hveq] at h1
      exact h1.trans (famEmb_mem L c _)
    have hloc : (locIdx L ⟨(a.1 i).val, by omega⟩).val = v.val := by
      dsimp only [fiberEquiv] at hvr
      rw [hi_eq] at hvr
      exact hvr.symm
    have hstep := famEmb_val_congr (L := L) hpL.symm
      (r₁ := ⟨v.val, by have := hgood c; omega⟩)
      (r₂ := locIdx L ⟨(a.1 i).val, by omega⟩) hloc.symm
    dsimp only [emb, famPrefixEmb]
    rw [hstep, famEmb_locIdx L ⟨(a.1 i).val, by omega⟩]
  · rintro ⟨i, hui, hvi⟩
    have hv_lt_u : emb v < emb u := by
      change (emb v).val < (emb u).val
      have := (a.1 i).isLt
      omega
    have hvu : v.val < u.val := by
      have h1 : (⟨v.val, by have := hgood c; omega⟩ : Fin (famCard L c)) <
          ⟨u.val, by have := hgood c; omega⟩ := (famEmb L c).lt_iff_lt.mp hv_lt_u
      exact h1
    let r : Fin (m - 1) := ⟨u.val - 1, by omega⟩
    refine ⟨r, by dsimp [r]; omega, ?_⟩
    dsimp only [fiberEquiv]
    have hr_eq : (⟨r.val + 1, by have := hgood c; omega⟩ : Fin (famCard L c)) =
        ⟨u.val, by have := hgood c; omega⟩ := Fin.ext (by dsimp [r]; omega)
    have hi_eq : (⟨(famEmb L c ⟨r.val + 1, by have := hgood c; omega⟩).val - 1,
        by omega⟩ : Fin (n - 1)) = i := by
      apply Fin.ext
      rw [hr_eq]
      change (emb u).val - 1 = i.val
      omega
    have hp_eq : (⟨(a.1 ⟨(famEmb L c ⟨r.val + 1, by have := hgood c; omega⟩).val - 1,
        by omega⟩).val, by omega⟩ : Fin n) = emb v := by
      apply Fin.ext
      rw [hi_eq]
      exact hvi.symm
    rw [hp_eq]
    dsimp only [emb, famPrefixEmb]
    exact (locIdx_famEmb_val L c ⟨v.val, by have := hgood c; omega⟩).symm

private lemma adjacent_proj_iff {n m k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hm : 1 ≤ m)
    (L : ValidLabel n k) (hgood : ∀ c : Fin k, m ≤ famCard L c)
    (a : { a : AttachmentChoices n // seed hk hkn a = L.1 }) (c : Fin k) (u v : Fin m) :
    Adjacent ((fiberEquiv hk hkn hm L hgood a).1 c) u v ↔
      Adjacent a.1 (famPrefixEmb L hgood c u) (famPrefixEmb L hgood c v) := by
  unfold Adjacent
  rw [childOf_proj_iff hk hkn hm L hgood a c u v, childOf_proj_iff hk hkn hm L hgood a c v u]

private lemma hasCommonSubtree_of_proj {n m k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hm : 1 ≤ m)
    (L₁ L₂ : ValidLabel n k)
    (hgood₁ : ∀ c : Fin k, m ≤ famCard L₁ c) (hgood₂ : ∀ c : Fin k, m ≤ famCard L₂ c)
    (a : { a : AttachmentChoices n // seed hk hkn a = L₁.1 })
    (b : { b : AttachmentChoices n // seed hk hkn b = L₂.1 })
    (c : Fin k) (size : ℕ)
    (h : HasCommonSubtree ((fiberEquiv hk hkn hm L₁ hgood₁ a).1 c)
      ((fiberEquiv hk hkn hm L₂ hgood₂ b).1 c) size) :
    HasCommonSubtree a.1 b.1 size := by
  obtain ⟨T, hconn, hacyc, left, right, hL, hR⟩ := h
  refine ⟨T, hconn, hacyc, left.trans (famPrefixEmb L₁ hgood₁ c),
    right.trans (famPrefixEmb L₂ hgood₂ c), ?_, ?_⟩
  · intro i j
    exact (hL i j).trans (adjacent_proj_iff hk hkn hm L₁ hgood₁ a c (left i) (left j))
  · intro i j
    exact (hR i j).trans (adjacent_proj_iff hk hkn hm L₂ hgood₂ b c (right i) (right j))

private def Fav (n : ℕ) (x : ℝ) (w : AttachmentChoices n × AttachmentChoices n) : Prop :=
  ∃ size : ℕ, (n : ℝ) ^ x ≤ (size : ℝ) ∧ HasCommonSubtree w.1 w.2 size

private lemma card_badInGood_bound (n m k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (hm : 1 ≤ m)
    (x y : ℝ) (hxy : (n : ℝ) ^ x ≤ (m : ℝ) ^ y) :
    (Finset.univ.filter (fun w : AttachmentChoices n × AttachmentChoices n =>
      ¬ Fav n x w ∧
        (∀ c : Fin k, m ≤ famSize hk hkn w.1 c) ∧
        (∀ c : Fin k, m ≤ famSize hk hkn w.2 c))).card *
      (Fintype.card (AttachmentChoices m × AttachmentChoices m)) ^ k ≤
    (Finset.univ.filter (fun u : AttachmentChoices m × AttachmentChoices m =>
      ¬ Fav m y u)).card ^ k *
      Fintype.card (AttachmentChoices n × AttachmentChoices n) := by
  let BadInGood := Finset.univ.filter (fun w : AttachmentChoices n × AttachmentChoices n =>
    ¬ Fav n x w ∧
      (∀ c : Fin k, m ≤ famSize hk hkn w.1 c) ∧
      (∀ c : Fin k, m ≤ famSize hk hkn w.2 c))
  let BadM := Finset.univ.filter (fun u : AttachmentChoices m × AttachmentChoices m => ¬ Fav m y u)
  let GoodLabels := Finset.univ.filter (fun p : ValidLabel n k × ValidLabel n k =>
    (∀ c : Fin k, m ≤ famCard p.1 c) ∧ (∀ c : Fin k, m ≤ famCard p.2 c))
  let M := Fintype.card (AttachmentChoices m × AttachmentChoices m)
  have hmaps : (BadInGood : Set _).MapsTo
      (fun w : AttachmentChoices n × AttachmentChoices n =>
        (seedLabel hk hkn w.1, seedLabel hk hkn w.2)) GoodLabels := by
    intro w hw
    simp only [BadInGood, GoodLabels, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw.2
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_mul]
  have hfiber_le : ∀ p ∈ GoodLabels,
      (BadInGood.filter (fun w => (seedLabel hk hkn w.1, seedLabel hk hkn w.2) = p)).card * M ^ k ≤
        BadM.card ^ k *
          (Finset.univ.filter (fun w : AttachmentChoices n × AttachmentChoices n =>
            (seedLabel hk hkn w.1, seedLabel hk hkn w.2) = p)).card := by
    rintro ⟨L₁, L₂⟩ hp
    simp only [GoodLabels, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hgood₁, hgood₂⟩ := hp
    let F₁ := { a : AttachmentChoices n // seed hk hkn a = L₁.1 }
    let F₂ := { b : AttachmentChoices n // seed hk hkn b = L₂.1 }
    let e₁ := fiberEquiv hk hkn hm L₁ hgood₁
    let e₂ := fiberEquiv hk hkn hm L₂ hgood₂
    let E : F₁ × F₂ ≃
        (Fin k → AttachmentChoices m × AttachmentChoices m) × (Rest n m k L₁ × Rest n m k L₂) :=
      { toFun := fun ⟨a, b⟩ => (fun c => ((e₁ a).1 c, (e₂ b).1 c), ((e₁ a).2, (e₂ b).2))
        invFun := fun ⟨g, r₁, r₂⟩ => (e₁.symm (fun c => (g c).1, r₁), e₂.symm (fun c => (g c).2, r₂))
        left_inv := fun ⟨a, b⟩ => by
          apply Prod.ext
          · exact e₁.symm_apply_apply a
          · exact e₂.symm_apply_apply b
        right_inv := fun ⟨g, r₁, r₂⟩ => by
          apply Prod.ext
          · funext c
            apply Prod.ext
            · exact congrArg (fun z => z.1 c) (e₁.apply_symm_apply (fun c => (g c).1, r₁))
            · exact congrArg (fun z => z.1 c) (e₂.apply_symm_apply (fun c => (g c).2, r₂))
          · apply Prod.ext
            · exact congrArg Prod.snd (e₁.apply_symm_apply (fun c => (g c).1, r₁))
            · exact congrArg Prod.snd (e₂.apply_symm_apply (fun c => (g c).2, r₂)) }
    have hcard_fib :
        (Finset.univ.filter (fun w : AttachmentChoices n × AttachmentChoices n =>
          (seedLabel hk hkn w.1, seedLabel hk hkn w.2) = (L₁, L₂))).card =
        M ^ k * (Fintype.card (Rest n m k L₁) * Fintype.card (Rest n m k L₂)) := by
      have h1 :
          (Finset.univ.filter (fun w : AttachmentChoices n × AttachmentChoices n =>
            (seedLabel hk hkn w.1, seedLabel hk hkn w.2) = (L₁, L₂))).card =
          Fintype.card (F₁ × F₂) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij
          (fun w hw =>
            (⟨w.1, congrArg Subtype.val (congrArg Prod.fst (Finset.mem_filter.mp hw).2)⟩,
             ⟨w.2, congrArg Subtype.val (congrArg Prod.snd (Finset.mem_filter.mp hw).2)⟩))
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro w₁ _ w₂ _ h
          exact Prod.ext (congrArg (fun z : F₁ × F₂ => z.1.1) h)
            (congrArg (fun z : F₁ × F₂ => z.2.1) h)
        · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ _
          refine ⟨(a, b), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
      rw [h1, Fintype.card_congr E, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_prod]
    let SubBad := { u : AttachmentChoices m × AttachmentChoices m // ¬ Fav m y u }
    have hcard_bad_le :
        (BadInGood.filter (fun w => (seedLabel hk hkn w.1, seedLabel hk hkn w.2) = (L₁, L₂))).card ≤
          BadM.card ^ k * (Fintype.card (Rest n m k L₁) * Fintype.card (Rest n m k L₂)) := by
      let S := BadInGood.filter (fun w => (seedLabel hk hkn w.1, seedLabel hk hkn w.2) = (L₁, L₂))
      have htarget :
          Fintype.card ((Fin k → SubBad) × (Rest n m k L₁ × Rest n m k L₂)) =
            BadM.card ^ k * (Fintype.card (Rest n m k L₁) * Fintype.card (Rest n m k L₂)) := by
        dsimp only [SubBad, BadM]
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod,
          Fintype.card_subtype]
      rw [← htarget, ← Fintype.card_coe S]
      let f : S → (Fin k → SubBad) × (Rest n m k L₁ × Rest n m k L₂) := fun ⟨w, hw⟩ =>
        let hpair := (Finset.mem_filter.mp hw).2
        let a : F₁ := ⟨w.1, congrArg Subtype.val (congrArg Prod.fst hpair)⟩
        let b : F₂ := ⟨w.2, congrArg Subtype.val (congrArg Prod.snd hpair)⟩
        (fun c => ⟨((e₁ a).1 c, (e₂ b).1 c), by
          rintro ⟨size, hsz, hsub⟩
          have hnot : ¬ Fav n x w := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2.1
          exact hnot ⟨size, le_trans hxy hsz,
            hasCommonSubtree_of_proj hk hkn hm L₁ L₂ hgood₁ hgood₂ a b c size hsub⟩⟩,
          ((e₁ a).2, (e₂ b).2))
      have hf : Function.Injective f := by
        rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ h
        let hpair₁ := (Finset.mem_filter.mp hw₁).2
        let hpair₂ := (Finset.mem_filter.mp hw₂).2
        let a₁ : F₁ := ⟨w₁.1, congrArg Subtype.val (congrArg Prod.fst hpair₁)⟩
        let b₁ : F₂ := ⟨w₁.2, congrArg Subtype.val (congrArg Prod.snd hpair₁)⟩
        let a₂ : F₁ := ⟨w₂.1, congrArg Subtype.val (congrArg Prod.fst hpair₂)⟩
        let b₂ : F₂ := ⟨w₂.2, congrArg Subtype.val (congrArg Prod.snd hpair₂)⟩
        have hE : E (a₁, b₁) = E (a₂, b₂) := by
          apply Prod.ext
          · funext c
            exact congrArg (fun z => (z.1 c).1) h
          · exact congrArg Prod.snd h
        have hab : (a₁, b₁) = (a₂, b₂) := E.injective hE
        apply Subtype.ext
        exact Prod.ext (congrArg (fun z : F₁ × F₂ => z.1.1) hab)
          (congrArg (fun z : F₁ × F₂ => z.2.1) hab)
      exact Fintype.card_le_of_injective f hf
    rw [hcard_fib]
    calc
      (BadInGood.filter (fun w => (seedLabel hk hkn w.1, seedLabel hk hkn w.2) = (L₁, L₂))).card * M ^ k
          ≤ (BadM.card ^ k * (Fintype.card (Rest n m k L₁) * Fintype.card (Rest n m k L₂))) * M ^ k :=
            Nat.mul_le_mul_right _ hcard_bad_le
      _ = BadM.card ^ k * (M ^ k * (Fintype.card (Rest n m k L₁) * Fintype.card (Rest n m k L₂))) := by
            ring
  calc
    ∑ p ∈ GoodLabels,
        (BadInGood.filter (fun w => (seedLabel hk hkn w.1, seedLabel hk hkn w.2) = p)).card * M ^ k
        ≤ ∑ p ∈ GoodLabels, BadM.card ^ k *
            (Finset.univ.filter (fun w : AttachmentChoices n × AttachmentChoices n =>
              (seedLabel hk hkn w.1, seedLabel hk hkn w.2) = p)).card :=
          Finset.sum_le_sum hfiber_le
    _ = BadM.card ^ k * ∑ p ∈ GoodLabels,
          (Finset.univ.filter (fun w : AttachmentChoices n × AttachmentChoices n =>
            (seedLabel hk hkn w.1, seedLabel hk hkn w.2) = p)).card :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ BadM.card ^ k * ∑ p ∈ (Finset.univ : Finset (ValidLabel n k × ValidLabel n k)),
          (Finset.univ.filter (fun w : AttachmentChoices n × AttachmentChoices n =>
            (seedLabel hk hkn w.1, seedLabel hk hkn w.2) = p)).card :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.subset_univ GoodLabels))
    _ = BadM.card ^ k * Fintype.card (AttachmentChoices n × AttachmentChoices n) := by
          congr 1
          rw [← Finset.card_eq_sum_card_fiberwise
            (f := fun w : AttachmentChoices n × AttachmentChoices n =>
              (seedLabel hk hkn w.1, seedLabel hk hkn w.2))
            (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
            Finset.card_univ]

/-! ### Section 4: Final real inequality and OMA.solution -/

private lemma one_sub_prob_eq (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    1 - probabilityOfLargeSubtree n x =
      ((Finset.univ.filter (fun w : AttachmentChoices n × AttachmentChoices n => ¬ Fav n x w)).card : ℝ) /
        (Fintype.card (AttachmentChoices n × AttachmentChoices n) : ℝ) := by
  unfold probabilityOfLargeSubtree
  have hN : (0 : ℝ) < (Fintype.card (AttachmentChoices n × AttachmentChoices n) : ℝ) := by
    rw [Fintype.card_prod]
    have hpos := card_attachmentChoices_pos n hn
    exact_mod_cast Nat.mul_pos hpos hpos
  have hfeq :
      (Finset.univ.filter (fun choices : AttachmentChoices n × AttachmentChoices n =>
        ∃ size : ℕ, (n : ℝ) ^ x ≤ (size : ℝ) ∧ HasCommonSubtree choices.1 choices.2 size)).card =
      (Finset.univ.filter (Fav n x)).card := by
    congr 1
    ext w
    simp [Fav]
  have hadd_nat :
      (Finset.univ.filter (Fav n x)).card +
        (Finset.univ.filter (fun w : AttachmentChoices n × AttachmentChoices n => ¬ Fav n x w)).card =
      Fintype.card (AttachmentChoices n × AttachmentChoices n) := by
    rw [← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not (s := Finset.univ) (Fav n x)
  have hadd :
      ((Finset.univ.filter (Fav n x)).card : ℝ) +
        ((Finset.univ.filter (fun w => ¬ Fav n x w)).card : ℝ) =
      (Fintype.card (AttachmentChoices n × AttachmentChoices n) : ℝ) := by
    exact_mod_cast hadd_nat
  rw [hfeq, one_sub_div (ne_of_gt hN)]
  congr 1
  linarith

lemma solve_H2 : OMA.R_arxiv_2609_30098_R1.H2 := by
  intro n m k hn hk hkn hm hmn x y hxy
  rw [one_sub_prob_eq n (by omega) x, one_sub_prob_eq m hm y]
  let N := Fintype.card (AttachmentChoices n × AttachmentChoices n)
  let M := Fintype.card (AttachmentChoices m × AttachmentChoices m)
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    dsimp only [N]
    rw [Fintype.card_prod]
    have hpos := card_attachmentChoices_pos n (by omega)
    exact_mod_cast Nat.mul_pos hpos hpos
  have hMpos : (0 : ℝ) < (M : ℝ) := by
    dsimp only [M]
    rw [Fintype.card_prod]
    have hpos := card_attachmentChoices_pos m hm
    exact_mod_cast Nat.mul_pos hpos hpos
  have hn1pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let BadN := Finset.univ.filter (fun w : AttachmentChoices n × AttachmentChoices n => ¬ Fav n x w)
  let BadPart := Finset.univ.filter (fun w : AttachmentChoices n × AttachmentChoices n =>
    ¬ ((∀ c : Fin k, m ≤ famSize hk hkn w.1 c) ∧
       (∀ c : Fin k, m ≤ famSize hk hkn w.2 c)))
  let BadInGood := Finset.univ.filter (fun w : AttachmentChoices n × AttachmentChoices n =>
    ¬ Fav n x w ∧
      (∀ c : Fin k, m ≤ famSize hk hkn w.1 c) ∧
      (∀ c : Fin k, m ≤ famSize hk hkn w.2 c))
  let BadM := Finset.univ.filter (fun u : AttachmentChoices m × AttachmentChoices m => ¬ Fav m y u)
  have hsplit : BadN.card ≤ BadPart.card + BadInGood.card := by
    have hsub : BadN ⊆ BadPart ∪ BadInGood := by
      intro w hw
      simp only [BadN, BadPart, BadInGood, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union] at hw ⊢
      by_cases hg : (∀ c : Fin k, m ≤ famSize hk hkn w.1 c) ∧
          (∀ c : Fin k, m ≤ famSize hk hkn w.2 c)
      · exact Or.inr ⟨hw, hg⟩
      · exact Or.inl hg
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le BadPart BadInGood)
  have hbadPart_real : (BadPart.card : ℝ) / (N : ℝ) ≤ 2 * (k : ℝ) ^ 2 * (m : ℝ) / ((n : ℝ) - 1) := by
    have hnat := card_badPart_bound n m k hn hk hkn hm hmn
    have hcast : (BadPart.card : ℝ) * ((n : ℝ) - 1) ≤ 2 * (k : ℝ) ^ 2 * (m : ℝ) * (N : ℝ) := by
      have h1 : ((BadPart.card * (n - 1) : ℕ) : ℝ) ≤ ((2 * k ^ 2 * m * N : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h1
      simpa [Nat.cast_mul, Nat.cast_pow] using h1
    rw [div_le_div_iff₀ hNpos hn1pos]
    linarith
  have hbadInGood_real : (BadInGood.card : ℝ) / (N : ℝ) ≤ ((BadM.card : ℝ) / (M : ℝ)) ^ k := by
    have hnat := card_badInGood_bound n m k hk hkn hm x y hxy
    have hcast : (BadInGood.card : ℝ) * (M : ℝ) ^ k ≤ (BadM.card : ℝ) ^ k * (N : ℝ) := by
      have h1 : ((BadInGood.card * M ^ k : ℕ) : ℝ) ≤ ((BadM.card ^ k * N : ℕ) : ℝ) := by
        exact_mod_cast hnat
      simpa [Nat.cast_mul, Nat.cast_pow] using h1
    rw [div_pow, div_le_div_iff₀ hNpos (pow_pos hMpos k)]
    exact hcast
  have hsplit_real : (BadN.card : ℝ) / (N : ℝ) ≤ (BadPart.card : ℝ) / (N : ℝ) + (BadInGood.card : ℝ) / (N : ℝ) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hsplit) (le_of_lt hNpos)
  exact hsplit_real.trans (add_le_add hbadPart_real hbadInGood_real)

end OMA_Arxiv260930098_R1_H2

theorem OMA.solution : OMA.R_arxiv_2609_30098_R1.H2 :=
  OMA_Arxiv260930098_R1_H2.solve_H2
